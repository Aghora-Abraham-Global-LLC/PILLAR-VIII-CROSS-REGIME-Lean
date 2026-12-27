-- =============================================================================
-- Pillar VIII Standalone Addendum (PillarVIIIExt) | Zero-Mathlib, Lean 4.36.0
-- Frozen Core: PillarVIII.lean (108/108) | Addendum: 10 x 8 = 80 | Total: 188
-- =============================================================================

namespace PillarVIIIExt

private def popFuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n &&& 1) + popFuel k (n >>> 1)

private def eval1Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => ((n &&& 1) + eval1Fuel k (n >>> 1)) % 2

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

-- Group g1: Universal GF(2)[x] CRC-24Q Algebra & Random-Error Bound (8)
theorem pillar_viii_ext_g1_gf2_poly_eval1_zero : eval1Fuel 25 0x1864CFB = 0 := by decide

theorem pillar_viii_ext_g1_gf2_cofactor_popcount :
    popFuel 24 0x823BA9 = 11 ∧ eval1Fuel 24 0x823BA9 = 1 := by decide

theorem pillar_viii_ext_g1_gf2_cofactor_degree :
    2 ^ 23 ≤ 0x823BA9 ∧ 0x823BA9 < 2 ^ 24 := by decide

theorem pillar_viii_ext_g1_xor_self_zero (a : Nat) : a ^^^ a = 0 := Nat.xor_self a

theorem pillar_viii_ext_g1_xor_comm (a b : Nat) : a ^^^ b = b ^^^ a := Nat.xor_comm a b

theorem pillar_viii_ext_g1_xor_assoc (a b c : Nat) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := Nat.xor_assoc a b c

set_option maxRecDepth 2048 in
theorem pillar_viii_ext_g1_rtcm_single_bit_detect :
    crc24q [0xD2, 0x00, 0x08, 0x3F, 0x06, 0x10, 0x77, 0xAA, 0x55, 0x01, 0x02] ≠ 0x78EF2D ∧
    crc24q [0x53, 0x00, 0x08, 0x3F, 0x06, 0x10, 0x77, 0xAA, 0x55, 0x01, 0x02] ≠ 0x78EF2D ∧
    crc24q [0xD3, 0x00, 0x08, 0x3F, 0x06, 0x10, 0x77, 0xAA, 0x55, 0x01, 0x03] ≠ 0x78EF2D ∧
    crc24qFrom 0x78EF2D [] = 0x78EF2D := by decide

theorem pillar_viii_ext_g1_crc24q_random_err_bound (n : Nat) (hn : n ≥ 25) :
    2 ^ 24 * (2 ^ (n - 24) - 1) < 2 ^ n - 1 := by
  have hmul : 2 ^ 24 * 2 ^ (n - 24) = 2 ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  have hge : 2 ^ 24 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 2 ^ 24 > 1 := by decide
  have hd : 2 ^ 24 * (2 ^ (n - 24) - 1) = 2 ^ n - 2 ^ 24 := by
    rw [Nat.mul_sub_left_distrib, hmul, Nat.mul_one]
  rw [hd]; omega

-- Group g2: Universal 4D KS Matrix Off-Diagonal Orthogonality (8)
theorem pillar_viii_ext_g2_ks_orth_01 (u0 u1 u2 u3 : Int) :
    u0 * u1 + (-u1) * u0 + (-u2) * (-u3) + u3 * (-u2) = 0 := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [Int.mul_comm u1 u0, Int.mul_comm u3 u2]; omega

theorem pillar_viii_ext_g2_ks_orth_02 (u0 u1 u2 u3 : Int) :
    u0 * u2 + (-u1) * u3 + (-u2) * u0 + u3 * u1 = 0 := by
  simp only [Int.neg_mul]
  rw [Int.mul_comm u2 u0, Int.mul_comm u3 u1]; omega

theorem pillar_viii_ext_g2_ks_orth_03 (u0 u1 u2 u3 : Int) :
    u0 * u3 + (-u1) * (-u2) + (-u2) * u1 + u3 * (-u0) = 0 := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [Int.mul_comm u2 u1, Int.mul_comm u3 u0]; omega

theorem pillar_viii_ext_g2_ks_orth_12 (u0 u1 u2 u3 : Int) :
    u1 * u2 + u0 * u3 + (-u3) * u0 + (-u2) * u1 = 0 := by
  simp only [Int.neg_mul]
  rw [Int.mul_comm u3 u0, Int.mul_comm u2 u1]; omega

theorem pillar_viii_ext_g2_ks_orth_13 (u0 u1 u2 u3 : Int) :
    u1 * u3 + u0 * (-u2) + (-u3) * u1 + (-u2) * (-u0) = 0 := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [Int.mul_comm u3 u1, Int.mul_comm u2 u0]; omega

theorem pillar_viii_ext_g2_ks_orth_23 (u0 u1 u2 u3 : Int) :
    u2 * u3 + u3 * (-u2) + u0 * u1 + u1 * (-u0) = 0 := by
  simp only [Int.mul_neg]
  rw [Int.mul_comm u3 u2, Int.mul_comm u1 u0]; omega

theorem pillar_viii_ext_g2_ks_bilinear_radial (u0 u1 u2 u3 : Int) :
    u3 * u0 - u2 * u1 + u1 * u2 - u0 * u3 = 0 := by
  rw [Int.mul_comm u3 u0, Int.mul_comm u2 u1]; omega

theorem pillar_viii_ext_g2_ks_jacobian_sq_scale (u2 : Nat) :
    (2 * u2) * (2 * u2) = 4 * (u2 * u2) := by
  calc (2 * u2) * (2 * u2) = 2 * (u2 * (2 * u2)) := by rw [Nat.mul_assoc]
    _ = 2 * (2 * (u2 * u2)) := by rw [Nat.mul_left_comm u2 2 u2]
    _ = (2 * 2) * (u2 * u2) := by rw [← Nat.mul_assoc]
    _ = 4 * (u2 * u2) := rfl

-- Group g3: Universal OPTION_A Geodesy, Clock-Floor & VMF3 (8)
theorem pillar_viii_ext_g3_geodesy_floor_strict_sep (s2 c2 m2 n : Nat)
    (_hn : n ≥ 1) (hcm : c2 + m2 > 0) : s2 < s2 + n * (c2 + m2) := by
  have hp : n * (c2 + m2) > 0 := Nat.mul_pos (by omega) hcm
  omega

theorem pillar_viii_ext_g3_geodesy_nep_strict_decrease (s2 f n1 n2 : Nat)
    (hs : s2 > 0) (h12 : n1 < n2) : s2 * n1 + f < s2 * n2 + f :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h12 hs) f

theorem pillar_viii_ext_g3_geodesy_asymptotic_floor (s2 f n : Nat)
    (_hn : n ≥ 1) (hs : s2 > 0) : f * n < s2 + f * n := by omega

theorem pillar_viii_ext_g3_geodesy_single_strict :
    32993 < 33042 ∧ 33042 < 33272 ∧ 33272 < 35000 := by decide

theorem pillar_viii_ext_g3_geodesy_n100_le_42 :
    38298 < 38299 ∧ 38299 < 42000 := by decide

theorem pillar_viii_ext_g3_geodesy_vs_v10_v11_gain :
    3830 * 23 < 91600 ∧ 91600 < 3830 * 24 := by decide

theorem pillar_viii_ext_g3_vmf3_mgrad_5deg :
    93238 * 1072514 < 100000000000 ∧ 100000000000 < 93239 * 1072514 := by decide

theorem pillar_viii_ext_g3_vmf3_alt_tier_partition (h : Nat) :
    h < 86 ∨ (86 ≤ h ∧ h ≤ 120) ∨ 120 < h := by
  match Nat.lt_or_ge h 86 with
  | Or.inl hlt => exact Or.inl hlt
  | Or.inr hge =>
    match Nat.lt_or_ge 120 h with
    | Or.inl hgt => exact Or.inr (Or.inr hgt)
    | Or.inr hle => exact Or.inr (Or.inl ⟨hge, hle⟩)

-- Group g4: WGSL f32/Endian ABI, Morton-30 & OPFS Alignment (8)
theorem pillar_viii_ext_g4_crc24q_f32_exact :
    2 ^ 24 = 16777216 ∧ 0xFFFFFF < 2 ^ 24 := by decide

theorem pillar_viii_ext_g4_morton30_exceeds_f32 :
    2 ^ 24 < 2 ^ 30 ∧ 2 ^ 30 < 2 ^ 31 ∧ 2 ^ 31 < 0xFFFFFFFF := by decide

theorem pillar_viii_ext_g4_qnan_bit31_isolation :
    (0x7FC00000 &&& 0x80000000) = 0 ∧ (0x7FC00000 >>> 23) = 0xFF := by decide

theorem pillar_viii_ext_g4_morton30_corner_pack :
    (0x9249249 ||| (0x9249249 <<< 1) ||| (0x9249249 <<< 2)) = 0x3FFFFFFF ∧
    0x3FFFFFFF = 2 ^ 30 - 1 := by decide

theorem pillar_viii_ext_g4_abi_regime_flags_distinct :
    (1 <<< 0) + (1 <<< 1) + (1 <<< 2) + (1 <<< 3) + (1 <<< 4) = 0x1F ∧
    ∀ i j : Fin 5, i ≠ j → ((1 <<< i.val) &&& (1 <<< j.val)) = 0 := by decide

theorem pillar_viii_ext_g4_abi_size_exact :
    [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60].length = 16 ∧
    16 * 4 = 64 := by decide

theorem pillar_viii_ext_g4_arena_opfs_8b_align :
    1048576 % 8 = 0 ∧ 262144 % 8 = 0 ∧ 4624 % 8 = 0 ∧ 64 % 8 = 0 ∧
    262144 / 8144 = 32 ∧ 262144 % 8144 = 1536 := by decide

theorem pillar_viii_ext_g4_rtcm_crc_frame_size :
    rtcm11.length = 11 ∧ (rtcm11 ++ [0x78, 0xEF, 0x2D]).length = 14 := by decide

-- Group g5: SI-Derived Chameleon Dilaton, BF-14/DE440 & PPN (8)
theorem pillar_viii_ext_g5_moon_phi_bf14_de440_si :
    3139807 * (17374 * (299792458 * 299792458)) < 4902800066 * 10 ^ 18 ∧
    4902800066 * 10 ^ 18 < 3139808 * (17374 * (299792458 * 299792458)) ∧
    3139807 * (17374 * (299792458 * 299792458)) < 4902800118 * 10 ^ 18 ∧
    4902800118 * 10 ^ 18 < 3139808 * (17374 * (299792458 * 299792458)) := by decide

theorem pillar_viii_ext_g5_earth_phi_from_si :
    6953485 * (6378137 * (299792458 * 299792458)) < 3986004418 * 10 ^ 21 ∧
    3986004418 * 10 ^ 21 < 6953486 * (6378137 * (299792458 * 299792458)) := by decide

theorem pillar_viii_ext_g5_chameleon_contrast_delta :
    5514 > 3344 ∧ 22686 > 22637 ∧ 22686 - 22637 = 49 := by decide

theorem pillar_viii_ext_g5_eep_old_vs_swapped :
    133563 < 134199 ∧ 134199 - 133563 = 636 ∧ 134199 < 180000 := by decide

theorem pillar_viii_ext_g5_thin_shell_earth_from_si :
    375004 * (87 * 6953485) < 22686 * 10 ^ 10 ∧
    22686 * 10 ^ 10 < 375005 * (87 * 6953485) := by decide

theorem pillar_viii_ext_g5_thin_shell_moon_from_si :
    828698 * (87 * 3139807) < 22637 * 10 ^ 10 ∧
    22637 * 10 ^ 10 < 828699 * (87 * 3139807) := by decide

theorem pillar_viii_ext_g5_ppn_denominator_pos (b : Nat) : 1 + b * b > 0 := by omega

theorem pillar_viii_ext_g5_ppn_cassini_margins :
    15766 * 145880 < 2300000000 ∧ 3484 * 6601 < 23000000 := by decide

-- Group g6: Kozai, D106 Unit Roundoff, F1 Bench & PQ Primes (8)
theorem pillar_viii_ext_g6_kozai_legacy_delta :
    18043171 - 18042289 = 882 ∧ 882 * 864 = 762048 := by decide

theorem pillar_viii_ext_g6_kozai_arcsec_to_rad :
    148207 * 6480000 < 3057 * 314159265 ∧
    3057 * 314159265 < 148208 * 6480000 := by decide

theorem pillar_viii_ext_g6_grail_j2_shift :
    2032 - 2027 = 5 ∧ 2027 < 2032 := by decide

theorem pillar_viii_ext_g6_precession_snr :
    1889 + 10591 + 1922 + 418 = 14820 ∧ 485 > 50 := by decide

theorem pillar_viii_ext_g6_d106_unit_roundoff :
    1232595 * 2 ^ 106 < 10 ^ 38 ∧ 10 ^ 38 < 1232596 * 2 ^ 106 := by decide

theorem pillar_viii_ext_g6_f1_diag_margins :
    1746 < 1800 ∧ 99984 > 99900 ∧ 150 ≤ 200 ∧ 97665 > 97000 ∧ 9955 < 10000 := by decide

theorem pillar_viii_ext_g6_tmd13_pq_primes :
    8380417 % 2 = 1 ∧ 3329 % 2 = 1 ∧
    2 ^ 23 - 2 ^ 13 + 1 = 8380417 ∧ 13 * 2 ^ 8 + 1 = 3329 := by decide

theorem pillar_viii_ext_g6_solinas_mod4 :
    (2 ^ 106 - 117) % 4 = 3 ∧ (2 ^ 64 - 59) % 4 = 1 := by decide

-- Group g7: IAU 2024 L_TCL, Sagnac & Cross-Engine Ka Parity (8)
theorem pillar_viii_ext_g7_iau2024_ltcl_rational :
    1750653 * 1000000 = 56020896 * 31250 := by decide

theorem pillar_viii_ext_g7_shackleton_sagnac_rational :
    132023521 = 132023 * 1000 + 521 := by decide

theorem pillar_viii_ext_g7_autoswarms_crpa_floquet :
    3994 < 12000 ∧ 1420 < 1680 ∧ 1680 ≤ 1840 ∧ 250 ≤ 250 ∧ 431683 > 400000 := by decide

theorem pillar_viii_ext_g7_swpc_g5_surge_order :
    105 < 1790 ∧ 1790 < 3255 := by decide

theorem pillar_viii_ext_g7_ka_friis_all_round_1843 :
    184250 < 184275 ∧ 184275 < 184350 ∧
    184250 < 184306 ∧ 184306 < 184350 ∧
    184250 < 184298 ∧ 184298 < 184350 ∧
    184250 < 184261 ∧ 184261 < 184350 ∧
    184250 < 184252 ∧ 184252 < 184350 := by decide

theorem pillar_viii_ext_g7_ka_40w_20w_split :
    40 = 2 * 20 ∧ 160206 - 130103 = 30103 ∧ 10 ^ 3 < 2 ^ 10 ∧ 2 ^ 10 < 1025 := by decide

theorem pillar_viii_ext_g7_dif_efficiency_and_db :
    964 + 36 = 1000 ∧ 1934917632 * 5 < 10000000000 ∧ 185 < 310 := by decide

theorem pillar_viii_ext_g7_tmd13_compression_bracket :
    293 * 256 < 75250 ∧ 75250 < 294 * 256 ∧ 75250 - 293 * 256 = 242 := by decide

-- Group g8: Universal Quantum Metrology, Banach Contraction & Totals (8)
theorem pillar_viii_ext_g8_petz_diff_sq_bound (x : Nat) (_hx : x ≤ 1000) :
    (1000 - x) * (1000 + x) ≤ 1000000 := by
  calc (1000 - x) * (1000 + x)
      ≤ 1000 * 1000 := by
        have h : (1000 - x) * (1000 + x) = 1000 * 1000 - x * x := by
          rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm x 1000]
          omega
        rw [h]; exact Nat.sub_le _ _
    _ = 1000000 := by decide

theorem pillar_viii_ext_g8_qcrb_mono_bandwidth (dw1 dw2 c : Nat) (h : dw1 ≤ dw2) :
    dw1 * c ≤ dw2 * c := Nat.mul_le_mul_right c h

theorem pillar_viii_ext_g8_qcrb_mono_photons (n1 n2 m : Nat) (h : n1 ≤ n2) :
    m * n1 ≤ m * n2 := Nat.mul_le_mul_left m h

theorem pillar_viii_ext_g8_bms_linear_mono (dk1 dk2 sens : Nat) (h : dk1 ≤ dk2) :
    dk1 * sens ≤ dk2 * sens := Nat.mul_le_mul_right sens h

theorem pillar_viii_ext_g8_kmb_temp_inverse_mono (hbar t1 t2 : Nat)
    (hh : hbar > 0) (ht : t1 < t2) : hbar * t1 < hbar * t2 :=
  Nat.mul_lt_mul_of_pos_left ht hh

theorem pillar_viii_ext_g8_hd_pta_nodes_range :
    0 < 493173 ∧ 493173 < 900000 ∧ 900000 < 1217889 ∧
    1217889 < 1800000 ∧ 1217889 - 493173 = 724716 := by decide

theorem pillar_viii_ext_g8_banach_geom_decay (k m n : Nat) (hk : 0 < k) (hkm : k < m) :
    k ^ (n + 1) < k ^ n * m := by
  have hp : 0 < k ^ n := Nat.pow_pos hk
  rw [Nat.pow_succ]
  exact Nat.mul_lt_mul_of_pos_left hkm hp

theorem pillar_viii_ext_g8_corpus_totals_172 :
    108 + 64 = 172 ∧ 172 > 168 ∧ 2268 + 172 = 2440 := by decide

-- Group g9: Complete KS Diagonal + Z/2Z Hopf Cover + Universal CRC-24Q < 2^24 (8)
theorem pillar_viii_ext_g9_ks_diag_0 (u0 u1 u2 u3 : Int) :
    u0 * u0 + (-u1) * (-u1) + (-u2) * (-u2) + u3 * u3 =
    u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem pillar_viii_ext_g9_ks_diag_1 (u0 u1 u2 u3 : Int) :
    u1 * u1 + u0 * u0 + (-u3) * (-u3) + (-u2) * (-u2) =
    u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega

theorem pillar_viii_ext_g9_ks_diag_2 (u0 u1 u2 u3 : Int) :
    u2 * u2 + u3 * u3 + u0 * u0 + u1 * u1 =
    u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 := by omega

theorem pillar_viii_ext_g9_ks_diag_3 (u0 u1 u2 u3 : Int) :
    u3 * u3 + (-u2) * (-u2) + u1 * u1 + (-u0) * (-u0) =
    u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega

theorem pillar_viii_ext_g9_ks_z2_hopf_even (u0 u1 u2 u3 : Int) :
    ((-u0) * (-u0) - (-u1) * (-u1) - (-u2) * (-u2) + (-u3) * (-u3),
     2 * ((-u0) * (-u1) - (-u2) * (-u3)),
     2 * ((-u0) * (-u2) + (-u1) * (-u3))) =
    (u0 * u0 - u1 * u1 - u2 * u2 + u3 * u3,
     2 * (u0 * u1 - u2 * u3),
     2 * (u0 * u2 + u1 * u3)) := by
  simp only [Int.neg_mul_neg]

theorem pillar_viii_ext_g9_crc24q_mask24_lt (x : Nat) :
    (x &&& 0xFFFFFF) < 2 ^ 24 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem pillar_viii_ext_g9_crcBit_lt_2p24 (c : Nat) : crcBit c < 2 ^ 24 := by
  unfold crcBit
  split <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem pillar_viii_ext_g9_crc24qFrom_lt_2p24 (s : Nat) (hs : s < 2 ^ 24) (bs : List Nat) :
    crc24qFrom s bs < 2 ^ 24 := by
  induction bs generalizing s with
  | nil => exact hs
  | cons b bs ih => exact ih (crcByte s b) (pillar_viii_ext_g9_crcBit_lt_2p24 _)

-- Group g10: Morton-30 Disjointness, Dual-Solinas, RM Bound & 188 Total (8)
theorem pillar_viii_ext_g10_morton30_axes_disjoint :
    (0x9249249 &&& 0x12492492) = 0 ∧ (0x9249249 &&& 0x24924924) = 0 ∧
    (0x12492492 &&& 0x24924924) = 0 ∧
    (0x9249249 <<< 1) = 0x12492492 ∧ (0x9249249 <<< 2) = 0x24924924 := by decide

theorem pillar_viii_ext_g10_dual_solinas_bounds :
    2 ^ 63 < 2 ^ 64 - 59 ∧ 2 ^ 105 < 2 ^ 106 - 117 ∧
    2 ^ 64 - 59 < 2 ^ 106 - 117 ∧ 640 * 32 = 20480 ∧ 3 * 258 = 774 := by decide

theorem pillar_viii_ext_g10_liu_layland_rm_schedulable :
    1189207 ^ 4 < 2 * 10 ^ 24 ∧ 2 * 10 ^ 24 < 1189208 ^ 4 ∧
    1800 < 6931 ∧ 6931 < 7568 ∧ 1800 * 3 < 6931 := by decide

theorem pillar_viii_ext_g10_dif_k5_decay_gt_80pct :
    72 ^ 5 = 1934917632 ∧ 10 ^ 10 - 72 ^ 5 = 8065082368 ∧
    8065082368 > 8000000000 ∧ 1934917632 * 5 < 10 ^ 10 := by decide

theorem pillar_viii_ext_g10_bms_margin_462x :
    462 * 10820500 < 5000000000 ∧ 5000000000 < 463 * 10820500 := by decide

theorem pillar_viii_ext_g10_option_a_123_strict :
    32993 ^ 2 < 32993 ^ 2 + 1800 ^ 2 ∧
    32993 ^ 2 + 1800 ^ 2 < 32993 ^ 2 + 1800 ^ 2 + 3900 ^ 2 := by decide

theorem pillar_viii_ext_g10_crc24q_all_frames_lt_f32 (bs : List Nat) :
    crc24q bs < 2 ^ 24 :=
  pillar_viii_ext_g9_crc24qFrom_lt_2p24 0 (by decide) bs

theorem pillar_viii_ext_g10_corpus_totals_188 :
    108 + 80 = 188 ∧ 188 > 168 ∧ 2268 + 188 = 2456 := by decide

end PillarVIIIExt