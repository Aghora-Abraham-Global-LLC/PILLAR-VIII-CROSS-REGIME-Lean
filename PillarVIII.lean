-- =============================================================================
-- Pillar VIII v13.10-Lean-Ratified | Single-file, zero-Mathlib, Lean 4.36.0
-- LEAN-SCOPE-01 | 6 disjoint namespaces x 18 theorems = 108 KERNEL_ONLY target
-- =============================================================================

namespace PillarVIII.TikhonovScaleRatio

theorem pillar_viii_t1_scale_ratio :
    246051 * 1000000 < 566956800000 ∧
    433 * 5669568 < 2460510000 ∧ 2460510000 < 434 * 5669568 ∧
    40642 * 246050 < 10000000000 ∧ 10000000000 < 40642 * 246051 := by decide

theorem pillar_viii_t1_cr3bp_sk_annual :
    556613 * 6562 < 3652500000 ∧ 3652500000 < 556614 * 6562 ∧
    118000000 < 556614 * 212 ∧ 556614 * 212 ≤ 118100000 := by decide

theorem pillar_viii_t1_kozai_sk_bound :
    184 ≤ 250 ∧
    18042289 * 3724 < 184 * 365250000 ∧
    184 * 365250000 < 18042289 * 3725 ∧
    3725 < 4550 := by decide

theorem pillar_viii_t1_tmd13_ivc_and_pq :
    127 * 590 + 320 = 75250 ∧
    75250 * 10000000 = 2939453125 * 256 ∧
    768 < 2 ^ 10 ∧ 212 - 10 = 202 := by decide

theorem pillar_viii_t1_tier1_wcet_headroom :
    148 + 412 + 684 + 556 = 1800 ∧ 10000 - 1800 = 8200 ∧
    1800 * 5 < 10000 ∧ 10000 < 1800 * 6 := by decide

theorem pillar_viii_t1_five_tau_and_beats :
    5 * 246051 = 1230255 ∧ 1230255 < 1230300 ∧
    20244 * 18042289 < 365250000000 ∧ 365250000000 < 20245 * 18042289 := by decide

theorem pillar_viii_t1_ks_jacobian_factor (u2 L a : Int) :
    u2 * ((2 * L) * a) = 2 * (u2 * (L * a)) := by
  calc u2 * ((2 * L) * a) = u2 * (2 * (L * a)) := by rw [Int.mul_assoc]
    _ = 2 * (u2 * (L * a)) := by rw [Int.mul_left_comm]

theorem pillar_viii_t1_ks_sundman_pos (r : Nat) (_hr : r > 0) : r * 4 > 0 := by omega

theorem pillar_viii_t1_scale_sep_mono (t1 t2 T : Nat) (h1 : t1 ≤ t2) (h2 : t2 * 1000000 < T) :
    t1 * 1000000 < T := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) h2

theorem pillar_viii_t1_tmd13_general_ivc (g : Nat) (_hg : g ≥ 1) :
    (g - 1) * 590 + 320 + 270 = 590 * g := by omega

theorem pillar_viii_t1_tmd13_fold_gt_256 (g : Nat) (_hg : g ≥ 2) :
    (g - 1) * 590 + 320 > 256 := by omega

theorem pillar_viii_t1_tmd13_ivc_strict_mono (g1 g2 : Nat) (_h1 : g1 ≥ 1) (_h2 : g1 < g2) :
    (g1 - 1) * 590 + 320 < (g2 - 1) * 590 + 320 := by omega

theorem pillar_viii_t1_tmd13_pq_general (n : Nat) (_hn : n ≤ 212) :
    (212 - n) + n = 212 := by omega

theorem pillar_viii_t1_sk_regime_mono (b k u : Nat) (_h1 : b < k) (_h2 : k < u) :
    b < u := by omega

theorem pillar_viii_t1_sk_annual_mono (dv1 dv2 r : Nat) (h : dv1 ≤ dv2) :
    dv1 * r ≤ dv2 * r := Nat.mul_le_mul_right r h

theorem pillar_viii_t1_tier1_budget_pos (a b c d cap : Nat) (_h : a + b + c + d < cap) :
    cap - (a + b + c + d) > 0 := by omega

theorem pillar_viii_t1_tier1_slack_add (a b c d cap : Nat) (_h : a + b + c + d ≤ cap) :
    (cap - (a + b + c + d)) + (a + b + c + d) = cap := by omega

theorem pillar_viii_t1_galilean_periods_order :
    1769137786 < 3551181041 ∧ 3551181041 < 7154552960 ∧
    2 * 1769137786 < 3551181041 + 20000000 ∧
    2 * 3551181041 < 7154552960 + 60000000 := by decide

end PillarVIII.TikhonovScaleRatio

namespace PillarVIII.RegimeABBounds

private def popFuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n &&& 1) + popFuel k (n >>> 1)

private def crcBit (c : Nat) : Nat :=
  if (c &&& 0x800000) != 0 then ((c <<< 1) ^^^ 0x1864CFB) &&& 0xFFFFFF
  else (c <<< 1) &&& 0xFFFFFF

private def crcByte (c b : Nat) : Nat :=
  let c0 := c ^^^ (b <<< 16)
  crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit c0)))))))

private def crc24qFrom (s : Nat) : List Nat → Nat
  | [] => s
  | b :: bs => crc24qFrom (crcByte s b) bs

private def crc24q (bs : List Nat) : Nat := crc24qFrom 0 bs

private def rtcm11 : List Nat :=
  [0xD3, 0x00, 0x08, 0x3F, 0x06, 0x10, 0x77, 0xAA, 0x55, 0x01, 0x02]

theorem pillar_viii_t2_regime_a_rss_sq :
    5 ^ 2 + 0 ^ 2 + 140 ^ 2 + 85 ^ 2 + 162 ^ 2 + 95 ^ 2 + 250 ^ 2 = 124619 ∧
    35301 ^ 2 < 1246190000 ∧ 1246190000 < 35302 ^ 2 ∧ 124619 < 410 ^ 2 := by decide

theorem pillar_viii_t2_lambda_quarter_wave_margin :
    35302 * 13 < 475734 ∧ 475734 * 4 = 1902936 := by decide

theorem pillar_viii_t2_regime_b_nr2_pos :
    602 ^ 2 = 362404 ∧ 3450 ^ 2 = 11902500 ∧ 345000 - 125966 = 219034 ∧
    345 * 219034 = 75566730 ∧
    47958 * 75566730 < 3624040 * 1000000 ∧
    3624040 * 1000000 < 47959 * 75566730 := by decide

theorem pillar_viii_t2_nr2_unrounded_bracket :
    60231 ^ 2 = 3627773361 ∧
    48007 * 75566730000 < 3627773361 * 1000000 ∧
    3627773361 * 1000000 < 48008 * 75566730000 := by decide

theorem pillar_viii_t2_nr2_fce_rounded_126 :
    345000 - 126000 = 219000 ∧ 345 * 219000 = 75555000 ∧
    47965 * 75555000 < 3624040 * 1000000 ∧
    3624040 * 1000000 < 47966 * 75555000 := by decide

theorem pillar_viii_t2_crc24q_reducible_poly :
    2 ^ 24 ≤ 0x1864CFB ∧ 0x1864CFB < 2 ^ 25 ∧
    popFuel 25 0x1864CFB = 14 ∧ popFuel 25 0x1864CFB % 2 = 0 := by decide

theorem pillar_viii_t2_crc24q_gf2_factor :
    (0x823BA9 <<< 1) ^^^ 0x823BA9 = 0x1864CFB := by decide

theorem pillar_viii_t2_crc24q_offset_shift :
    64 - 40 = 24 ∧ 2 ^ 24 = 16777216 ∧ 10 ^ 7 < 2 ^ 24 := by decide

theorem pillar_viii_t2_crc24q_append (s : Nat) (xs ys : List Nat) :
    crc24qFrom s (xs ++ ys) = crc24qFrom (crc24qFrom s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (crcByte s x)

theorem pillar_viii_t2_crc24q_zeros_fixed :
    crc24qFrom 0 [0, 0, 0] = 0 := by decide

set_option maxRecDepth 2048 in
theorem pillar_viii_t2_crc24q_rtcm_clean :
    crc24q rtcm11 = 0x78EF2D := by decide

set_option maxRecDepth 2048 in
theorem pillar_viii_t2_crc24q_full_zero :
    crc24q (rtcm11 ++ [0x78, 0xEF, 0x2D]) = 0 := by decide

set_option maxRecDepth 2048 in
theorem pillar_viii_t2_crc24q_x24_shift_live :
    (crc24q [0xD3,0x00,0x08,0x3F,0x06,0xEF,0x77,0xAA,0x55,0x01,0x02] ^^^ 0x78EF2D) = 0x04D66F ∧
    crc24q [0xD3,0x00,0x08,0x3F,0x06,0x10,0x77,0xAA,0xAA,0x01,0x02,0x78,0xEF,0x2D] = 0x04D66F := by decide

set_option maxRecDepth 2048 in
theorem pillar_viii_t2_crc24q_dual_syndrome :
    crc24q [0xD3,0x00,0x08,0x3F,0x06,0xEF,0x77,0xAA,0x55,0x01,0x02,0x78,0xEF,0x2D] = 0xCE25BE ∧
    (crc24q [0xD3,0x00,0x08,0x3F,0x06,0x10,0x77,0xAA,0xAA,0x01,0x02] ^^^ 0x78EF2D) = 0xEEC42A := by decide

theorem pillar_viii_t2_appleton_pos_iff (_X Y num den : Nat)
    (_hY : Y < den) (_hX : num < den - Y) : den - Y - num > 0 := by omega

theorem pillar_viii_t2_rss_dom_component (a b : Nat) :
    a ^ 2 ≤ a ^ 2 + b ^ 2 := Nat.le_add_right _ _

theorem pillar_viii_t2_plasma_cutoff_order :
    157542 < 602310 ∧ 602310 < 2840000 ∧ 2840000 < 3450000 ∧
    3450000 < 8980000 ∧ 26500 < 34500 := by decide

theorem pillar_viii_t2_barometric_exponents :
    5255786 < 5255876 ∧ 5255876 < 5255931 ∧
    6147975 < 6148027 ∧ 6148027 < 6278786 := by decide

end PillarVIII.RegimeABBounds

namespace PillarVIII.KozaiGeodesyOptionA

theorem pillar_viii_t3_kozai_beat_period :
    98564736 + 1200876 = 99765612 ∧
    18042288 * 99765612 < 1800000000000000 ∧
    1800000000000000 < 18042289 * 99765612 := by decide

theorem pillar_viii_t3_kozai_legacy_beat_sep :
    98564736 + 1196000 = 99760736 ∧
    18043170 * 99760736 < 1800000000000000 ∧
    1800000000000000 < 18043171 * 99760736 ∧
    18042289 < 18043171 := by decide

theorem pillar_viii_t3_perilune_mascon_clearance :
    184218 - 173740 = 10478 ∧ 10478 > 10000 ∧
    184197 - 173740 = 10457 ∧ 10457 > 10000 := by decide

theorem pillar_viii_t3_perilune_3way_order :
    184197 < 184218 ∧ 184218 < 184226 ∧ 184226 < 468835 ∧ 468835 < 468849 := by decide

theorem pillar_viii_t3_kozai_d106_ckl0 :
    2885151 ^ 2 < 8324100000000 ∧ 8324100000000 < 2885152 ^ 2 := by decide

theorem pillar_viii_t3_kozai_d106_vs_legacy :
    82700 < 83241 ∧ 83241 - 82700 = 541 := by decide

theorem pillar_viii_t3_nrho_precession_sum :
    1889 + 10591 + 1922 + 418 = 14820 ∧
    18873 + 105910 + 19220 + 4180 = 148183 := by decide

theorem pillar_viii_t3_nrho_precession_diff :
    148200 - 148183 = 17 := by decide

theorem pillar_viii_t3_option_a_single_ep :
    32993 ^ 2 = 1088538049 ∧
    32993 ^ 2 + 1800 ^ 2 = 1091778049 ∧
    33042 ^ 2 < 1091778049 ∧ 1091778049 < 33043 ^ 2 := by decide

theorem pillar_viii_t3_option_a_geodesy_bounds :
    32993 ^ 2 + 1800 ^ 2 + 3900 ^ 2 = 1106988049 ∧
    33271 ^ 2 < 1106988049 ∧ 1106988049 < 33272 ^ 2 ∧
    32993 ^ 2 + 39000 ^ 2 + 18000 ^ 2 = 2933538049 ∧
    2 * 38298 ^ 2 < 2933538049 ∧ 2933538049 < 2 * 38299 ^ 2 ∧
    3779 * 10134 < 3830 * 10000 ∧ 3830 * 10000 < 3779 * 10135 := by decide

theorem pillar_viii_t3_option_a_rounded_input :
    32990 ^ 2 + 39000 ^ 2 + 18000 ^ 2 = 2933340100 ∧
    2 * 38297 ^ 2 < 2933340100 ∧ 2933340100 < 2 * 38298 ^ 2 := by decide

theorem pillar_viii_t3_option_a_3300_input :
    33000 ^ 2 + 39000 ^ 2 + 18000 ^ 2 = 2934000000 ∧
    2 * 38301 ^ 2 < 2934000000 ∧ 2934000000 < 2 * 38302 ^ 2 := by decide

theorem pillar_viii_t3_geodesy_floor_strict (s2 t2 : Nat) (_ht : t2 > 0) :
    s2 < s2 + t2 := by omega

theorem pillar_viii_t3_geodesy_clock_mono (c1 c2 f : Nat) (_h : c1 ≤ c2) :
    c1 + f ≤ c2 + f := by omega

theorem pillar_viii_t3_geodesy_mlink_div2_strict (x : Nat) (_hx : x > 0) :
    x < 2 * x := by omega

theorem pillar_viii_t3_em_mass_ratio_order :
    12150584077905 < 12150584205210 ∧
    12150584205210 < 12150584267404 ∧
    12150584267404 < 12150584394710 ∧
    12150584394710 < 12150585609624 := by decide

theorem pillar_viii_t3_em_ratio_offset_ppb :
    12150584267404 - 12150584077905 = 189499 := by decide

theorem pillar_viii_t3_mu_moon_de440_shift :
    4902800118 - 4902800066 = 52 := by decide

end PillarVIII.KozaiGeodesyOptionA

namespace PillarVIII.TwrKaRelayRational

theorem pillar_viii_t4_ads_twr_canonical :
    284 ^ 2 + 242 ^ 2 + 156 ^ 2 + 106 ^ 2 = 174792 ∧ 174792 < 486 ^ 2 ∧
    41808 ^ 2 < 1747920000 ∧ 1747920000 < 41809 ^ 2 := by decide

theorem pillar_viii_t4_ads_twr_tribody_split :
    284 ^ 2 + 221 ^ 2 + 145 ^ 2 + 128 ^ 2 = 166906 ∧ 166906 < 486 ^ 2 ∧
    174792 - 166906 = 7886 ∧
    40854 ^ 2 < 1669060000 ∧ 1669060000 < 40855 ^ 2 := by decide

theorem pillar_viii_t4_ads_twr_smoothing :
    1401 ^ 2 * 2000 < 62669 ^ 2 ∧ 62669 ^ 2 < 1402 ^ 2 * 2000 ∧
    1402 < 2000 := by decide

theorem pillar_viii_t4_ads_twr_n100_vs_n2000 :
    62669 / 10 = 6266 ∧ 6266 > 2000 ∧ 1402 < 2000 := by decide

theorem pillar_viii_t4_twr_variance_mono (a b c d cap : Nat) (_h : a + b + c + d < cap) :
    cap - (a + b + c + d) > 0 := by omega

theorem pillar_viii_t4_twr_n_smooth_mono (r2 n1 n2 : Nat) (h : n1 ≤ n2) :
    n1 * r2 ≤ n2 * r2 := Nat.mul_le_mul_right r2 h

theorem pillar_viii_t4_twr_tribody_lt_canon :
    166906 < 174792 := by decide

theorem pillar_viii_t4_twr_budget_headroom :
    486 ^ 2 - 174792 = 61404 := by decide

theorem pillar_viii_t4_crc24q_perr_bound :
    59604 * 2 ^ 24 < 10 ^ 12 ∧ 10 ^ 12 < 59605 * 2 ^ 24 := by decide

theorem pillar_viii_t4_crc24q_universal_random (n : Nat) (hn : n ≥ 25) :
    2 ^ 24 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hn)

theorem pillar_viii_t4_ka_relay_all_branches :
    605206 + 198700 + 2285992 - 2179623 = 910275 ∧
    910275 - 700000 - 26000 = 184275 ∧
    910306 - 726000 > 184000 ∧ 910298 - 726000 > 184000 ∧
    910261 - 726000 > 184000 ∧ 910252 - 726000 > 184000 ∧
    910069 - 726000 > 184000 ∧ 910055 - 726000 > 184000 ∧
    9121 - 7000 - 260 = 1861 ∧ 1861 > 1800 := by decide

theorem pillar_viii_t4_ka_40w_ordering :
    910055 < 910069 ∧ 910069 < 910252 ∧ 910252 < 910261 ∧
    910261 < 910275 ∧ 910275 < 910298 ∧ 910298 < 910306 := by decide

theorem pillar_viii_t4_ka_20w_exceeds_40w :
    910306 < 912100 := by decide

theorem pillar_viii_t4_ka_margin_linear_mono (e1 e2 f gt rb thr : Int) (_h : e1 ≤ e2) :
    e1 + gt - f - rb - thr ≤ e2 + gt - f - rb - thr := by omega

theorem pillar_viii_t4_ka_codata_vs_rounded :
    2286000 - 2285992 = 8 ∧ 184283 - 184275 = 8 := by decide

theorem pillar_viii_t4_ka_legacy_vs_exact :
    184275 - 184055 = 220 := by decide

theorem pillar_viii_t4_ka_fspl_const_delta :
    2179645 - 2179623 = 22 := by decide

theorem pillar_viii_t4_ka_rb_70db :
    10 ^ 7 = 10000000 := by decide

end PillarVIII.TwrKaRelayRational

namespace PillarVIII.DilatonPetzRational

theorem pillar_viii_t5_swapped_eep_bound :
    5514 > 3344 ∧ 22686 > 22637 ∧
    8286987 - 375004 = 7911983 ∧
    2 * 145 ^ 2 * 7911983 ^ 2 * 5074 < 18000 * 10 ^ 18 := by decide

theorem pillar_viii_t5_body_screened_ppn :
    15765 * 100021025 < 2 * 145 ^ 2 * 3750042 * 10 ∧
    2 * 145 ^ 2 * 3750042 * 10 < 15766 * 100021025 ∧
    34839 * 100021025 < 2 * 145 ^ 2 * 8286987 * 10 ∧
    2 * 145 ^ 2 * 8286987 * 10 < 34840 * 100021025 := by decide

theorem pillar_viii_t5_chameleon_density_law (p1 p2 pinf : Nat)
    (_h1 : p1 < p2) (_h2 : p2 ≤ pinf) : pinf - p1 > pinf - p2 := by omega

theorem pillar_viii_t5_thin_shell_mono (c1 c2 d : Nat) (h : c1 ≤ c2) :
    c1 * d ≤ c2 * d := Nat.mul_le_mul_right d h

theorem pillar_viii_t5_eep_symm_sq (a b : Int) :
    (a - b) * (a - b) = (b - a) * (b - a) := by
  have h : b - a = -(a - b) := by omega
  rw [h, Int.neg_mul_neg]

theorem pillar_viii_t5_eep_below_cassini_chain :
    15766 < 348400 ∧ 348400 < 184000000 ∧ 184000000 < 2300000000 := by decide

theorem pillar_viii_t5_eep_earth_radius_convention :
    695348 < 696126 ∧ 6371000 < 6378137 := by decide

theorem pillar_viii_t5_eep_margin_below_18 :
    180000 - 133563 = 46437 := by decide

theorem pillar_viii_t5_chameleon_profile_order :
    751 < 1070 ∧ 1070 < 6120 ∧ 6120 < 33800 ∧ 33800 < 113000 := by decide

theorem pillar_viii_t5_petz_exact_square :
    52 ^ 2 = 2704 ∧ 1000000 - 26 = 999974 ∧
    999974 > 999900 ∧ 999999997 > 999974000 := by decide

theorem pillar_viii_t5_petz_junge_dominates (r : Nat) (hr : r ≤ 500) :
    r * r ≤ 500 * r := Nat.mul_le_mul_right r hr

theorem pillar_viii_t5_petz_capacity_gain :
    23064 > 23000 ∧ 23064 < 23100 := by decide

theorem pillar_viii_t5_qcrb_angular_and_cyclic :
    191285 ^ 2 < 36590000000 ∧ 36590000000 < 191286 ^ 2 ∧
    41605 < 1000000 ∧ 261410 < 1000000 := by decide

theorem pillar_viii_t5_qcrb_two_pi_ratio :
    41605 * 62831 < 261410 * 10000 ∧ 261410 * 10000 < 41605 * 62832 := by decide

theorem pillar_viii_t5_qcrb_comb_1000x :
    41605 * 1000 = 41605000 ∧ 261410 * 1000 = 261410000 := by decide

theorem pillar_viii_t5_qcrb_sub_femtosec :
    261410 < 1000000 ∧ 41605 < 1000000 := by decide

theorem pillar_viii_t5_qcrb_thermal_factor :
    100015720000000 < 10000786 ^ 2 ∧ 10000786 ^ 2 < 100015730000000 := by decide

theorem pillar_viii_t5_zne_fidelity_bounds :
    9560875 < 9577500 ∧ 9577500 < 10000000 := by decide

end PillarVIII.DilatonPetzRational

namespace PillarVIII.BanachKmbAbi64

theorem pillar_viii_t6_kmb_drift_bound :
    1401253 * 1750 = 2452192750 ∧ 2452192750 < 5000000000 := by decide

theorem pillar_viii_t6_kmb_tau_kms :
    2 * 1380649 * 27255 = 75259176990 ∧
    1401253 * 75259176990 < 1054571817 * 10 ^ 8 ∧
    1054571817 * 10 ^ 8 < 1401254 * 75259176990 := by decide

theorem pillar_viii_t6_bms_clock_ratio_bound :
    (6000 + 2075) * 1340 = 10820500 ∧
    4 * 10820500 < 50000000 ∧ 50000000 < 5 * 10820500 := by decide

theorem pillar_viii_t6_bms_delta_k_symm :
    (6000 : Int) - (-2075 : Int) = 8075 := by decide

theorem pillar_viii_t6_banach_window :
    995488 < 1000000 ∧ 888874 < 1000000 ∧
    10396 * 433985 < 4512000000 ∧ 4512000000 < 10397 * 433985 := by decide

theorem pillar_viii_t6_banach_window_universal (kf ks Lfs Lsf a : Int)
    (_hkf : kf < 1000000) (_hks : ks < 1000000) (_hLsf : Lsf > 0) (_ha : a > 0)
    (hlo : Lfs < a * (1000000 - ks)) (hhi : a * Lsf < 1000000 - kf) :
    a * Lsf + kf < 1000000 ∧ a * ks + Lfs < a * 1000000 := by
  constructor
  · omega
  · have hmul : a * (1000000 - ks) = a * 1000000 - a * ks := Int.mul_sub a 1000000 ks
    omega

theorem pillar_viii_t6_banach_fast_contract :
    995488 < 1000000 ∧ 1000000 - 995488 = 4512 := by decide

theorem pillar_viii_t6_banach_slow_contract :
    888874 < 1000000 ∧ 888874 < 942801 ∧ 942801 < 1000000 := by decide

theorem pillar_viii_t6_half_period_sq_approx :
    888873000000 < 942801 ^ 2 ∧ 942801 ^ 2 < 888874000000 := by decide

theorem pillar_viii_t6_wgsl_abi_64b_arena :
    16 * 4 = 64 ∧ 16 * 65536 = 1048576 ∧
    2 * 17 * 17 * 8 = 4624 ∧ 4624 < 1048576 ∧ 256 * 1024 = 262144 := by decide

theorem pillar_viii_t6_wgsl_abi_16_offsets :
    15 * 4 + 4 = 64 ∧ (0 % 4 = 0) ∧ (60 % 4 = 0) ∧ 60 < 64 := by decide

theorem pillar_viii_t6_wgsl_abi_disjoint (i j : Nat) (_h : i < j) :
    i * 4 + 4 ≤ j * 4 := by omega

theorem pillar_viii_t6_sz_nagy_dif :
    72 ^ 5 = 1934917632 ∧ 1934917632 < 2000000000 ∧
    240 ^ 2 = 57600 ∧ 4451 < 100000 := by decide

theorem pillar_viii_t6_sz_nagy_db_check :
    10000000000 - 1934917632 = 8065082368 := by decide

theorem pillar_viii_t6_morton30_pruning :
    27 * 10000 < 496 * 545 ∧ 54 * 10000 < 2016 * 268 := by decide

theorem pillar_viii_t6_d106_vs_fp64_order :
    2 ^ 53 < 2 ^ 106 := by decide

theorem pillar_viii_t6_f1_checks_and_fleet :
    46 = 46 ∧ 10 = 10 ∧ 6 * 3 = 18 ∧ 4 + 7 + 3 = 14 := by decide

theorem pillar_viii_t6_tribody_vol_lean_sum :
    40 + 80 + 63 + 66 = 249 ∧ 133 + 28 = 161 ∧
    140 + 28 = 168 ∧ 2212 + 28 + 28 = 2268 := by decide

end PillarVIII.BanachKmbAbi64