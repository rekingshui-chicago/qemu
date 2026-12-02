/*
 * The per-CPU TranslationBlock jump cache.
 *
 *  Copyright (c) 2003 Fabrice Bellard
 *
 * SPDX-License-Identifier: GPL-2.0-or-later
 */

#ifndef ACCEL_TCG_TB_JMP_CACHE_H
#define ACCEL_TCG_TB_JMP_CACHE_H

/*
 * 14 bits: 128 slots per 4K page (TB_JMP_PAGE_BITS = 7).  Guests made of
 * very small TBs (Windows 9x averages ~11 bytes per TB) put far more than
 * 64 TB entry points on a hot page, which guarantees conflict misses with
 * the previous 12-bit geometry.
 */
#define TB_JMP_CACHE_BITS 14
#define TB_JMP_CACHE_SIZE (1 << TB_JMP_CACHE_BITS)

/*
 * Accessed in parallel; all accesses to 'tb' must be atomic.
 * For TARGET_TB_PCREL, accesses to 'pc' must be protected by
 * a load_acquire/store_release to 'tb'.
 */
struct CPUJumpCache {
    struct {
        TranslationBlock *tb;
#if TARGET_TB_PCREL
        target_ulong pc;
#endif
    } array[TB_JMP_CACHE_SIZE];
    /*
     * Slots filled since the last flush (single-threaded TCG only), so that
     * a flush after few lookups does not clear all of the array.
     * n_dirty > TB_JMP_DIRTY_MAX means the list overflowed.
     */
#define TB_JMP_DIRTY_MAX 1024
    uint32_t n_dirty;
    uint16_t dirty[TB_JMP_DIRTY_MAX];
};

static inline TranslationBlock *
tb_jmp_cache_get_tb(CPUJumpCache *jc, uint32_t hash)
{
#if TARGET_TB_PCREL
    /* Use acquire to ensure current load of pc from jc. */
    return qatomic_load_acquire(&jc->array[hash].tb);
#else
    /* Use rcu_read to ensure current load of pc from *tb. */
    return qatomic_rcu_read(&jc->array[hash].tb);
#endif
}

static inline target_ulong
tb_jmp_cache_get_pc(CPUJumpCache *jc, uint32_t hash, TranslationBlock *tb)
{
#if TARGET_TB_PCREL
    return jc->array[hash].pc;
#else
    return tb_pc(tb);
#endif
}

static inline void
tb_jmp_cache_set(CPUJumpCache *jc, uint32_t hash,
                 TranslationBlock *tb, target_ulong pc)
{
    if (jc->n_dirty < TB_JMP_DIRTY_MAX) {
        jc->dirty[jc->n_dirty++] = hash;
    } else {
        jc->n_dirty = TB_JMP_DIRTY_MAX + 1;
    }
#if TARGET_TB_PCREL
    jc->array[hash].pc = pc;
    /* Use store_release on tb to ensure pc is written first. */
    qatomic_store_release(&jc->array[hash].tb, tb);
#else
    /* Use the pc value already stored in tb->pc. */
    qatomic_set(&jc->array[hash].tb, tb);
#endif
}

#endif /* ACCEL_TCG_TB_JMP_CACHE_H */
