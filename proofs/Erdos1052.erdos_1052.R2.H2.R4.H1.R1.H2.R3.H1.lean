import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R3
import Mathlib

/-!
Complete proof of OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R3.H1:
1. Lucas strengthening: for k >= 2 and every prime q | 2^(2^k) + 1, 2^(k + 2) | q - 1.
2. Universal 3-adic shift-tree obstruction: for every odd prime p with p % 3 = 2 or
   Even ((p + 1).factorization 2), 1 <= (T p).factorization 3.
-/

namespace Erdos1052R2H2R4H1R1H2R3H1

private lemma half_succ_eq {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
    1 + p = 2 * ((1 + p) / 2) := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  omega

private lemma T_ne_zero {T : ℕ →* ℕ} (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    ∀ n : ℕ, n ≠ 0 → T n ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · rw [h1, map_one]
      exact one_ne_zero
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      rw [map_mul]
      refine mul_ne_zero ?_ (ih m hmlt hm0)
      by_cases hp2 : p = 2
      · rw [hp2, hT2]
        exact two_ne_zero
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        rw [hTp p hp hp3, half_succ_eq hp hp3, map_mul, hT2]
        have hh_lt : (1 + p) / 2 < p * m := by
          have hp_le : p ≤ p * m := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hm0)
          omega
        exact mul_ne_zero (by omega) (mul_ne_zero two_ne_zero (ih _ hh_lt (by omega)))

private lemma lucas_fermat_factor {k q : ℕ} (hk : 2 ≤ k)
    (hq : q ∈ (2 ^ (2 ^ k : ℕ) + 1).primeFactors) :
    2 ^ (k + 2) ∣ q - 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ 2 ^ (2 ^ k : ℕ) + 1 := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2pow : 2 ∣ 2 ^ (2 ^ k : ℕ) := dvd_pow_self 2 (by positivity)
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hqdvd
    omega
  have : Fact q.Prime := ⟨hqp⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hqd2 : q ∣ 2 := by
      have := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      exact this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hqd2)
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have : (2 : ZMod q) = 0 := by linear_combination -h
    exact h2ne0 this
  have h2pow_neg : (2 : ZMod q) ^ (2 ^ k : ℕ) = -1 := by
    have h0 : ((2 ^ (2 ^ k : ℕ) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
    push_cast at h0
    linear_combination h0
  have h2pow_one : (2 : ZMod q) ^ (2 ^ (k + 1) : ℕ) = 1 := by
    rw [pow_succ, pow_mul, h2pow_neg]
    norm_num
  have hord2 : orderOf (2 : ZMod q) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (h2pow_neg ▸ hneg_ne) h2pow_one
  have hdvd1 : 2 ^ (k + 1) ∣ q - 1 := by
    rw [← hord2]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
  have h8 : 8 ∣ q - 1 :=
    (show 8 ∣ 2 ^ (k + 1) from by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact Nat.pow_dvd_pow 2 (by omega)).trans hdvd1
  have hqmod8 : q % 8 = 1 := by
    have hqgt : 1 < q := hqp.one_lt
    omega
  have hsq2 : IsSquare (2 : ZMod q) :=
    (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hqmod8)
  obtain ⟨s, hs⟩ := hsq2
  have hs2 : s ^ 2 = 2 := by rw [sq, ← hs]
  have hsne0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hs2
    exact h2ne0 hs2.symm
  have hspow_neg : s ^ (2 ^ (k + 1) : ℕ) = -1 := by
    rw [pow_succ', pow_mul, hs2, h2pow_neg]
  have hspow_one : s ^ (2 ^ (k + 2) : ℕ) = 1 := by
    rw [pow_succ, pow_mul, hspow_neg]
    norm_num
  have hords : orderOf s = 2 ^ (k + 2) :=
    orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (hspow_neg ▸ hneg_ne) hspow_one
  rw [← hords]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hsne0)

private lemma exists_prime_mod_three_eq_two {m : ℕ} (hm_odd : Odd m) (hm3 : m % 3 = 2) :
    ∃ r, Nat.Prime r ∧ 3 ≤ r ∧ r ∣ m ∧ r % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm1 : m ≠ 1 := by omega
    obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hr2 : r ≠ 2 := fun h => hm_odd.not_two_dvd_nat (h ▸ hrm)
    have hr3 : 3 ≤ r := by have := hrp.two_le; omega
    have hr_ne3 : r ≠ 3 := by
      rintro rfl
      omega
    have hr_mod : r % 3 = 1 ∨ r % 3 = 2 := by
      have hnd : ¬ 3 ∣ r := fun h =>
        hr_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hrp).mp h).symm
      omega
    rcases hr_mod with hr1 | hr2m
    · obtain ⟨t, rfl⟩ := hrm
      have ht_odd : Odd t := (Nat.odd_mul.mp hm_odd).2
      have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h => by subst h; omega
      have ht_lt : t < r * t := lt_mul_of_one_lt_left ht_pos hrp.one_lt
      have ht3 : t % 3 = 2 := by
        rw [Nat.mul_mod, hr1] at hm3
        omega
      obtain ⟨q, hqp, hq3, hqt, hqm⟩ := ih t ht_lt ht_odd ht3
      exact ⟨q, hqp, hq3, dvd_mul_of_dvd_right hqt r, hqm⟩
    · exact ⟨r, hrp, hr3, hrm, hr2m⟩

private lemma three_dvd_T_of_mod_three_eq_two {T : ℕ →* ℕ}
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hpmod : p % 3 = 2) :
    3 ∣ T p := by
  have h3dvd : 3 ∣ 1 + p := by omega
  obtain ⟨m, hm⟩ := h3dvd
  rw [hTp p hp hp3, hm, map_mul, hTp 3 (by decide) (by decide)]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) p

private lemma v3_T_ge_one {T : ℕ →* ℕ} (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hcond : p % 3 = 2 ∨ Even ((p + 1).factorization 2)) :
    1 ≤ (T p).factorization 3 := by
  have hTnz := T_ne_zero hT2 hTp
  have h3_dvd : 3 ∣ T p := by
    rcases hcond with hpmod | heven
    · exact three_dvd_T_of_mod_three_eq_two hTp hp hp3 hpmod
    · by_cases hp_eq3 : p = 3
      · subst hp_eq3
        rw [hTp 3 (by decide) (by decide)]
        exact dvd_mul_right 3 _
      · have hnd3 : ¬ 3 ∣ p := fun h =>
          hp_eq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
        by_cases hpmod2 : p % 3 = 2
        · exact three_dvd_T_of_mod_three_eq_two hTp hp hp3 hpmod2
        · have hpmod1 : p % 3 = 1 := by omega
          set a := (p + 1).factorization 2
          set m := (p + 1) / 2 ^ a
          have hpow_dvd : 2 ^ a ∣ p + 1 := Nat.ordProj_dvd (p + 1) 2
          have hmul_eq : 2 ^ a * m = p + 1 := Nat.mul_div_cancel' hpow_dvd
          have hm_not2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
          have hm_odd : Odd m := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ =>
            hm_not2 ⟨t, by omega⟩
          have hpow_mod3 : 2 ^ a % 3 = 1 := by
            obtain ⟨t, ht⟩ := heven
            have hstep : ∀ n : ℕ, 2 ^ (2 * n) % 3 = 1 := by
              intro n
              induction n with
              | zero => decide
              | succ n ih =>
                rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, Nat.mul_mod, ih]
                decide
            rw [ht, ← two_mul]
            exact hstep t
          have hm3 : m % 3 = 2 := by
            have hmod : (2 ^ a * m) % 3 = (p + 1) % 3 := by rw [hmul_eq]
            rw [Nat.mul_mod, hpow_mod3] at hmod
            omega
          obtain ⟨r, hrp, hr3, hrm, hrmod⟩ := exists_prime_mod_three_eq_two hm_odd hm3
          have hr_dvd_p1 : r ∣ 1 + p := by
            have : m ∣ 1 + p := ⟨2 ^ a, by rw [add_comm, ← hmul_eq, mul_comm]⟩
            exact hrm.trans this
          have hTr_dvd : T r ∣ T (1 + p) := map_dvd T hr_dvd_p1
          have h3Tr : 3 ∣ T r := three_dvd_T_of_mod_three_eq_two hTp hrp hr3 hrmod
          rw [hTp p hp hp3]
          exact dvd_mul_of_dvd_right (h3Tr.trans hTr_dvd) p
  exact Nat.Prime.factorization_pos_of_dvd (by decide) (hTnz p hp.ne_zero) h3_dvd

end Erdos1052R2H2R4H1R1H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R3.H1 := by
  intro T hT2 hTp
  refine ⟨fun k hk q hq => Erdos1052R2H2R4H1R1H2R3H1.lucas_fermat_factor hk hq,
    fun p hp hp3 hcond => Erdos1052R2H2R4H1R1H2R3H1.v3_T_ge_one hT2 hTp hp hp3 hcond⟩
