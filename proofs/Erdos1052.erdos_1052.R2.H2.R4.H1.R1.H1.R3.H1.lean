import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R3
import Mathlib

/-!
Complete proof of OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R3.H1:
for every odd n >= 1,
  1 + sum_{p in n.primeFactors} (if p % 3 = 1 then 1 else v_p(n)) <= v_3(T(2^n + 1)).
-/

namespace Erdos1052R2H2R4H1R1H1R3H1

private lemma T_ne_zero {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    ∀ n, n ≠ 0 → T n ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hle : n ≤ 2
    · interval_cases n
      · exact absurd rfl hn
      · simp
      · simp [h2]
    by_cases hp : Nat.Prime n
    · rw [hstep n hp (by omega),
        OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.half_eq hp (by omega), map_mul, h2]
      have hhalf_ne : (1 + n) / 2 ≠ 0 := by omega
      have hhalf_lt : (1 + n) / 2 < n := by omega
      exact mul_ne_zero hp.ne_zero (mul_ne_zero (by decide) (ih _ hhalf_lt hhalf_ne))
    · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq_lt : n / d < n := Nat.div_lt_self (by omega) (by omega)
      have hq_ne : n / d ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at he
        omega
      rw [← he, map_mul]
      exact mul_ne_zero (ih d hdn (by omega)) (ih (n / d) hq_lt hq_ne)

private lemma T_fac3_dvd {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    (T a).factorization 3 ≤ (T b).factorization 3 := by
  obtain ⟨c, rfl⟩ := hab
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [map_mul, Nat.factorization_mul (T_ne_zero h2 hstep a ha) (T_ne_zero h2 hstep c hc),
    Finsupp.add_apply]
  exact Nat.le_add_right _ _

private lemma T_fac3_prod {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x ≠ 0) :
    (T (∏ x ∈ S, f x)).factorization 3 = ∑ x ∈ S, (T (f x)).factorization 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    have hS0 : ∀ x ∈ S, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod0 : (∏ x ∈ S, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS0
    rw [Nat.factorization_mul (T_ne_zero h2 hstep _ ha0) (T_ne_zero h2 hstep _ hprod0),
      Finsupp.add_apply, ih hS0]

private lemma factor_two_mod_three (n : ℕ) :
    n % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    have hn2 : 2 ≤ n := by omega
    by_cases hp : n.Prime
    · exact ⟨n, hp, dvd_refl n, h⟩
    · obtain ⟨p, hp_pr, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨b, rfl⟩ := hpn
      by_cases h2 : p % 3 = 2
      · exact ⟨p, hp_pr, dvd_mul_right .., h2⟩
      · have hb : b % 3 = 2 := by
          rw [Nat.mul_mod] at h
          have := Nat.mod_lt p (by decide : 0 < 3)
          have := Nat.mod_lt b (by decide : 0 < 3)
          interval_cases x : p % 3 <;> interval_cases y : b % 3 <;> omega
        have hb_lt : b < p * b := by
          have hb_pos : 0 < b := by omega
          nlinarith [hp_pr.two_le]
        obtain ⟨q, hq, hd, hr⟩ := ih b hb_lt hb
        exact ⟨q, hq, dvd_mul_of_dvd_right hd _, hr⟩

private lemma T_fac3_three {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    1 ≤ (T 3).factorization 3 := by
  have hd : 3 ∣ T 3 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.input_dvd T h2 hstep 3 (by decide)
  exact (Nat.prime_three.dvd_iff_one_le_factorization (T_ne_zero h2 hstep 3 (by decide))).mp hd

private lemma T_fac3_of_prime_mod_three_eq_two {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hmod : q % 3 = 2) :
    1 ≤ (T q).factorization 3 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h3d : 3 ∣ 1 + q := by omega
  have h3T : 3 ∣ T (1 + q) :=
    h3d.trans (OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.input_dvd T h2 hstep (1 + q) (by omega))
  have h3Tq : 3 ∣ T q := by
    rw [hstep q hq hq3]
    exact dvd_mul_of_dvd_right h3T q
  exact (Nat.prime_three.dvd_iff_one_le_factorization (T_ne_zero h2 hstep q hq.ne_zero)).mp h3Tq

private lemma T_fac3_of_odd_mod_three_eq_two {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    {m : ℕ} (hodd : Odd m) (hmod : m % 3 = 2) :
    1 ≤ (T m).factorization 3 := by
  obtain ⟨q, hq, hqm, hqmod⟩ := factor_two_mod_three m hmod
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hodd.not_two_dvd_nat hqm
  exact (T_fac3_of_prime_mod_three_eq_two h2 hstep hq hq2 hqmod).trans
    (T_fac3_dvd h2 hstep hodd.pos.ne' hqm)

private lemma T_fac3_of_prime_mod_eight_eq_three {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 3) :
    1 ≤ (T q).factorization 3 := by
  by_cases hq3 : q = 3
  · subst hq3
    exact T_fac3_three h2 hstep
  by_cases hmod2 : q % 3 = 2
  · exact T_fac3_of_prime_mod_three_eq_two h2 hstep hq (by omega) hmod2
  have hmod1 : q % 3 = 1 := by
    have hnd : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
    omega
  let u := (1 + q) / 4
  have hu_eq : 1 + q = 4 * u := by dsimp [u]; omega
  have hu_odd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have hu_mod : u % 3 = 2 := by dsimp [u]; omega
  have hu_fac : 1 ≤ (T u).factorization 3 := T_fac3_of_odd_mod_three_eq_two h2 hstep hu_odd hu_mod
  have hu_dvd : u ∣ 1 + q := ⟨4, by rw [mul_comm, hu_eq]⟩
  have h1 : (T u).factorization 3 ≤ (T (1 + q)).factorization 3 :=
    T_fac3_dvd h2 hstep (by omega) hu_dvd
  have h2le : (T (1 + q)).factorization 3 ≤ (T q).factorization 3 := by
    rw [hstep q hq (by omega),
      Nat.factorization_mul hq.ne_zero (T_ne_zero h2 hstep (1 + q) (by omega)),
      Finsupp.add_apply]
    exact Nat.le_add_left _ _
  exact hu_fac.trans (h1.trans h2le)

private lemma prime_dvd_two_pow_odd_add_one_mod_eight {n q : ℕ} (hn : Odd n)
    (hq : q.Prime) (hd : q ∣ 2 ^ n + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨j, rfl⟩ := hn
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2d : 2 ∣ 2 ^ (2 * j + 1) := dvd_pow_self 2 (by omega)
    have h2m : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hd
    omega
  have hsq_dvd : q ∣ (2 ^ (j + 1)) ^ 2 + 2 := by
    have heq : (2 ^ (j + 1)) ^ 2 + 2 = 2 * (2 ^ (2 * j + 1) + 1) := by
      rw [← pow_mul]
      have : (j + 1) * 2 = (2 * j + 1) + 1 := by omega
      rw [this, pow_succ']
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right hd 2
  have h0 : (((2 ^ (j + 1)) ^ 2 + 2 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hsq_dvd
  push_cast at h0
  have hneg2 : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (j + 1), ?_⟩
    rw [← sq]
    linear_combination -h0
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hnot5 : q % 8 ≠ 5 := by
    intro h5
    have hneg1 : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    obtain ⟨a, ha⟩ := hneg1
    obtain ⟨b, hb⟩ := hneg2
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha
      exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) ha
    have hinv : a⁻¹ * a⁻¹ = -1 := by
      have h1 : (a * a) * (a⁻¹ * a⁻¹) = 1 := by
        calc (a * a) * (a⁻¹ * a⁻¹) = (a * a⁻¹) * (a * a⁻¹) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ ha0]
          _ = 1 := mul_one 1
      rw [← ha] at h1
      linear_combination -h1
    have htwo : IsSquare (2 : ZMod q) := by
      refine ⟨b * a⁻¹, ?_⟩
      calc (2 : ZMod q) = (-1 : ZMod q) * (-2 : ZMod q) := by ring
        _ = (a⁻¹ * a⁻¹) * (b * b) := by rw [← hinv, hb]
        _ = (b * a⁻¹) * (b * a⁻¹) := by ring
    have hmod := (ZMod.exists_sq_eq_two_iff hq2).mp htwo
    omega
  have hnot7 : q % 8 ≠ 7 := by
    intro h7
    have htwo : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
    obtain ⟨a, ha⟩ := htwo
    obtain ⟨b, hb⟩ := hneg2
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha
      exact h2ne ha
    have hmul : (2 : ZMod q) * (a⁻¹ * a⁻¹) = 1 := by
      rw [ha]
      calc (a * a) * (a⁻¹ * a⁻¹) = (a * a⁻¹) * (a * a⁻¹) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ ha0]
        _ = 1 := mul_one 1
    have hneg1 : IsSquare (-1 : ZMod q) := by
      refine ⟨b * a⁻¹, ?_⟩
      calc (-1 : ZMod q) = (-1 : ZMod q) * 1 := by ring
        _ = (-1 : ZMod q) * ((2 : ZMod q) * (a⁻¹ * a⁻¹)) := by rw [hmul]
        _ = (-2 : ZMod q) * (a⁻¹ * a⁻¹) := by ring
        _ = (b * b) * (a⁻¹ * a⁻¹) := by rw [hb]
        _ = (b * a⁻¹) * (b * a⁻¹) := by ring
    have hmod := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
    omega
  omega

private lemma exists_prime_mod_eight_eq_three {m : ℕ}
    (hall : ∀ q : ℕ, q.Prime → q ∣ m → q % 8 = 1 ∨ q % 8 = 3) (hm : m % 8 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 8 = 3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm2 : 2 ≤ m := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    obtain ⟨b, rfl⟩ := hpm
    have hp8 := hall p hp (dvd_mul_right p b)
    rcases hp8 with h1 | h3
    · have hb8 : b % 8 = 3 := by
        rw [Nat.mul_mod, h1] at hm
        have := Nat.mod_lt b (by decide : 0 < 8)
        omega
      have hb_lt : b < p * b := by
        have hb_pos : 0 < b := by omega
        nlinarith [hp.two_le]
      obtain ⟨q, hq, hqb, hq8⟩ := ih b hb_lt (fun q hq hdb => hall q hq (dvd_mul_of_dvd_right hdb p)) hb8
      exact ⟨q, hq, dvd_mul_of_dvd_right hqb p, hq8⟩
    · exact ⟨p, hp, dvd_mul_right p b, h3⟩

private lemma three_dvd_two_pow_odd_add_one {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow 2 1

private lemma two_pow_odd_add_one_dvd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) :
    2 ^ a + 1 ∣ 2 ^ b + 1 := by
  obtain ⟨t, rfl⟩ := hab
  have ht : Odd t := hb.of_dvd_nat (dvd_mul_left t a)
  rw [pow_mul]
  simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2 ^ a) 1

private lemma odd_quot_mod_three {m p : ℕ} (hm : Odd m) (hp : Odd p) :
    ((2 ^ (m * p) + 1) / (2 ^ m + 1)) % 3 = p % 3 := by
  let M : ℕ := 2 ^ m
  have hdvd : M + 1 ∣ M ^ p + 1 := by
    simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow M 1
  let Q : ℕ := (M ^ p + 1) / (M + 1)
  have hQ_mul : (M + 1) * Q = M ^ p + 1 := Nat.mul_div_cancel' hdvd
  have hgeo : ∀ n : ℕ, ((M : ℤ) + 1) * ∑ j ∈ Finset.range n, (-(M : ℤ)) ^ j =
      1 - (-(M : ℤ)) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeo_p := hgeo p
  rw [hp.neg_pow] at hgeo_p
  have hQ_int : (Q : ℤ) = ∑ j ∈ Finset.range p, (-(M : ℤ)) ^ j := by
    have hmul_z : ((M : ℤ) + 1) * (Q : ℤ) = ((M : ℤ) + 1) * ∑ j ∈ Finset.range p, (-(M : ℤ)) ^ j := by
      rw [hgeo_p]
      have hz : ((M + 1) * Q : ℤ) = (M ^ p + 1 : ℤ) := by exact_mod_cast hQ_mul
      linarith
    have hne : ((M : ℤ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hmul_z
  have hcast : ((Q : ℤ) : ZMod 3) = ((∑ j ∈ Finset.range p, (-(M : ℤ)) ^ j : ℤ) : ZMod 3) :=
    congrArg Int.cast hQ_int
  push_cast at hcast
  have hM3 : (M : ZMod 3) = -1 := by
    dsimp only [M]
    push_cast
    rw [show (2 : ZMod 3) = -1 by decide, hm.neg_one_pow]
  have hnegM : (-(M : ZMod 3)) = 1 := by rw [hM3]; ring
  simp only [hnegM, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcast
  have hmod : Q ≡ p [MOD 3] := (ZMod.natCast_eq_natCast_iff Q p 3).mp hcast
  change Q % 3 = p % 3 at hmod
  simpa only [Q, M, ← pow_mul] using hmod

private lemma T_fac3_prime_pow_quot {T : ℕ →* ℕ} (h2 : T 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (if p % 3 = 1 then 1 else e) ≤ (T ((2 ^ (p ^ e) + 1) / 3)).factorization 3 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  by_cases hmod1 : p % 3 = 1
  · simp only [if_pos hmod1]
    have hdvd_p : 2 ^ p + 1 ∣ 2 ^ (p ^ e) + 1 :=
      two_pow_odd_add_one_dvd (hp_odd.pow) (dvd_pow_self p (by omega))
    have h3p : 3 ∣ 2 ^ p + 1 := three_dvd_two_pow_odd_add_one hp_odd
    have h3pe : 3 ∣ 2 ^ (p ^ e) + 1 := three_dvd_two_pow_odd_add_one (hp_odd.pow)
    let Q := (2 ^ p + 1) / 3
    have hQ_mul : 3 * Q = 2 ^ p + 1 := Nat.mul_div_cancel' h3p
    have hQ_dvd : Q ∣ (2 ^ (p ^ e) + 1) / 3 := by
      obtain ⟨c, hc⟩ := hdvd_p
      refine ⟨c, ?_⟩
      have hmul : 3 * ((2 ^ (p ^ e) + 1) / 3) = 3 * (Q * c) := by
        rw [Nat.mul_div_cancel' h3pe, hc, ← hQ_mul, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
    have h8 : 8 ∣ 2 ^ p := by
      have : 2 ^ 3 ∣ 2 ^ p := pow_dvd_pow 2 (by have := hp.two_le; omega)
      simpa using this
    have hQ8 : Q % 8 = 3 := by omega
    have hall : ∀ q : ℕ, q.Prime → q ∣ Q → q % 8 = 1 ∨ q % 8 = 3 := fun q hq hqQ =>
      prime_dvd_two_pow_odd_add_one_mod_eight hp_odd hq
        (hqQ.trans ⟨3, by rw [mul_comm, hQ_mul]⟩)
    obtain ⟨q, hq, hqQ, hq8⟩ := exists_prime_mod_eight_eq_three hall hQ8
    have hRne0 : (2 ^ (p ^ e) + 1) / 3 ≠ 0 := by
      have hmul := Nat.mul_div_cancel' h3pe
      have hpos : 0 < 2 ^ (p ^ e) + 1 := by positivity
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    exact (T_fac3_of_prime_mod_eight_eq_three h2 hstep hq hq8).trans
      (T_fac3_dvd h2 hstep hRne0 (hqQ.trans hQ_dvd))
  · simp only [if_neg hmod1]
    clear he
    induction e with
    | zero => simp
    | succ e ih =>
      have h3e : 3 ∣ 2 ^ (p ^ e) + 1 := three_dvd_two_pow_odd_add_one (hp_odd.pow)
      have h3e1 : 3 ∣ 2 ^ (p ^ (e + 1)) + 1 := three_dvd_two_pow_odd_add_one (hp_odd.pow)
      have hstep_dvd : 2 ^ (p ^ e) + 1 ∣ 2 ^ (p ^ (e + 1)) + 1 :=
        two_pow_odd_add_one_dvd (hp_odd.pow) (pow_dvd_pow p (Nat.le_succ e))
      set R := (2 ^ (p ^ e) + 1) / 3
      set Q := (2 ^ (p ^ (e + 1)) + 1) / (2 ^ (p ^ e) + 1)
      have hsplit : (2 ^ (p ^ (e + 1)) + 1) / 3 = R * Q := by
        have hmul : 3 * ((2 ^ (p ^ (e + 1)) + 1) / 3) = 3 * (R * Q) := by
          rw [Nat.mul_div_cancel' h3e1, ← mul_assoc, Nat.mul_div_cancel' h3e,
            Nat.mul_div_cancel' hstep_dvd]
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
      have hR0 : R ≠ 0 := by
        have hmul : 3 * R = 2 ^ (p ^ e) + 1 := Nat.mul_div_cancel' h3e
        have hpos : 0 < 2 ^ (p ^ e) + 1 := by positivity
        intro h0
        rw [h0, mul_zero] at hmul
        omega
      have hQ0 : Q ≠ 0 := by
        have hmul : (2 ^ (p ^ e) + 1) * Q = 2 ^ (p ^ (e + 1)) + 1 := Nat.mul_div_cancel' hstep_dvd
        have hpos : 0 < 2 ^ (p ^ (e + 1)) + 1 := by positivity
        intro h0
        rw [h0, mul_zero] at hmul
        omega
      have hQ_odd : Odd Q := by
        have hmul := Nat.mul_div_cancel' hstep_dvd
        have hpow_even : Even (2 ^ (p ^ (e + 1))) :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 (pow_ne_zero _ hp.ne_zero))
        have hodd_rhs : Odd (2 ^ (p ^ (e + 1)) + 1) := hpow_even.add_odd (by decide)
        exact hodd_rhs.of_dvd_nat ⟨2 ^ (p ^ e) + 1, by rw [mul_comm, hmul]⟩
      have hQ_mod : Q % 3 = p % 3 := by
        simpa only [Q, pow_succ] using odd_quot_mod_three (hp_odd.pow (n := e)) hp_odd
      have hQ_fac3 : 1 ≤ (T Q).factorization 3 := by
        by_cases hp3 : p = 3
        · have h3Q : 3 ∣ Q := Nat.dvd_of_mod_eq_zero (by rw [hQ_mod, hp3])
          exact (T_fac3_three h2 hstep).trans (T_fac3_dvd h2 hstep hQ0 h3Q)
        · have hpmod2 : p % 3 = 2 := by
            have hnd : ¬ 3 ∣ p := fun hd =>
              hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
            omega
          exact T_fac3_of_odd_mod_three_eq_two h2 hstep hQ_odd (hQ_mod.trans hpmod2)
      rw [hsplit, map_mul, Nat.factorization_mul (T_ne_zero h2 hstep R hR0) (T_ne_zero h2 hstep Q hQ0),
        Finsupp.add_apply]
      omega

private lemma not_three_dvd_quot_of_ne_three {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ 3 ∣ (2 ^ (p ^ e) + 1) / 3 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h3d : 3 ∣ 2 ^ (p ^ e) + 1 := three_dvd_two_pow_odd_add_one (hp_odd.pow)
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have hnd2 : ¬ 2 ∣ p := hp_odd.not_two_dvd_nat
    have hnd3 : ¬ 3 ∣ p := fun hd =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
    omega
  have hpe6 : (p ^ e) % 6 = 1 ∨ (p ^ e) % 6 = 5 := by
    clear h3d
    induction e with
    | zero => left; simp
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rcases hp6 with h' | h' <;> simp [h, h']
  let q := (p ^ e) / 6
  let r := (p ^ e) % 6
  have hdm : 6 * q + r = p ^ e := Nat.div_add_mod (p ^ e) 6
  have h26 : 2 ^ 6 ≡ 1 [MOD 9] := by decide
  have hpow : 2 ^ (p ^ e) ≡ 2 ^ r [MOD 9] := by
    rw [← hdm, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (h26.pow q).mul_right (2 ^ r)
  have hnot9 : ¬ 9 ∣ 2 ^ (p ^ e) + 1 := by
    intro h9
    have hrem : (2 ^ (p ^ e) + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
    change 2 ^ (p ^ e) % 9 = 2 ^ r % 9 at hpow
    rcases hpe6 with hr | hr
    · have : 2 ^ r % 9 = 2 := by dsimp [r]; rw [hr]; decide
      omega
    · have : 2 ^ r % 9 = 5 := by dsimp [r]; rw [hr]; decide
      omega
  intro hd
  apply hnot9
  have hmul : 3 * ((2 ^ (p ^ e) + 1) / 3) = 2 ^ (p ^ e) + 1 := Nat.mul_div_cancel' h3d
  rw [← hmul]
  exact Nat.mul_dvd_mul_left 3 hd

private lemma coprime_prime_pow_quot {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hne : p ≠ q) :
    Nat.Coprime ((2 ^ (p ^ e) + 1) / 3) ((2 ^ (q ^ d) + 1) / 3) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  let r := (Nat.gcd ((2 ^ (p ^ e) + 1) / 3) ((2 ^ (q ^ d) + 1) / 3)).minFac
  have hrp : r.Prime := Nat.minFac_prime hg
  have hr_dvd_p : r ∣ (2 ^ (p ^ e) + 1) / 3 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hr_dvd_q : r ∣ (2 ^ (q ^ d) + 1) / 3 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hr3 : r ≠ 3 := by
    intro hr3_eq
    by_cases hp3 : p = 3
    · exact not_three_dvd_quot_of_ne_three hq hq2 (by omega) (hr3_eq ▸ hr_dvd_q)
    · exact not_three_dvd_quot_of_ne_three hp hp2 hp3 (hr3_eq ▸ hr_dvd_p)
  have h3p : 3 ∣ 2 ^ (p ^ e) + 1 := three_dvd_two_pow_odd_add_one ((hp.odd_of_ne_two hp2).pow)
  have h3q : 3 ∣ 2 ^ (q ^ d) + 1 := three_dvd_two_pow_odd_add_one ((hq.odd_of_ne_two hq2).pow)
  have hd_add_p : r ∣ 2 ^ (p ^ e) + 1 :=
    hr_dvd_p.trans ⟨3, by rw [mul_comm, Nat.mul_div_cancel' h3p]⟩
  have hd_add_q : r ∣ 2 ^ (q ^ d) + 1 :=
    hr_dvd_q.trans ⟨3, by rw [mul_comm, Nat.mul_div_cancel' h3q]⟩
  have hsq_sub : ∀ m, 2 ^ m + 1 ∣ 2 ^ (2 * m) - 1 := fun m => by
    refine ⟨2 ^ m - 1, ?_⟩
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by decide)
    have hpow : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    zify [h1, h2] at hpow ⊢
    linear_combination hpow
  have hd_p : r ∣ 2 ^ (2 * p ^ e) - 1 := hd_add_p.trans (hsq_sub (p ^ e))
  have hd_q : r ∣ 2 ^ (2 * q ^ d) - 1 := hd_add_q.trans (hsq_sub (q ^ d))
  have hgcd_r := OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R3.prime_dvd_two_pow_sub_one_gcd
    hrp hd_p hd_q
  have hcop_pq : Nat.Coprime (p ^ e) (q ^ d) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow e d
  have hgcd_exp : Nat.gcd (2 * p ^ e) (2 * q ^ d) = 2 := by
    rw [Nat.gcd_mul_left, hcop_pq.gcd_eq_one, mul_one]
  rw [hgcd_exp] at hgcd_r
  have heq3 : r = 3 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp (by simpa using hgcd_r)
  exact hr3 heq3

private lemma prod_dvd_of_pairwise_coprime {S : Finset ℕ} {f : ℕ → ℕ} {N : ℕ}
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ a ∈ S, f a ∣ N) :
    (∏ a ∈ S, f a) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hsub : (S : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)) :=
      hcop.mono (by simp)
    have hprod_dvd : (∏ x ∈ S, f x) ∣ N :=
      ih hsub (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have ha_cop : Nat.Coprime (f a) (∏ x ∈ S, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S)) hprod_dvd

end Erdos1052R2H2R4H1R1H1R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R3.H1 := by
  classical
  intro T hT2 hTstep n hn
  set S := n.primeFactors
  let f : ℕ → ℕ := fun p => (2 ^ (p ^ n.factorization p) + 1) / 3
  have hp_props : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hn.not_two_dvd_nat hpd
    exact ⟨hpp, hp2, (hpp.dvd_iff_one_le_factorization hn0).mp hpd⟩
  have hf_dvd : ∀ p ∈ S, f p ∣ 2 ^ n + 1 := by
    intro p hp
    obtain ⟨hpp, hp2, _⟩ := hp_props p hp
    have h3d : 3 ∣ 2 ^ (p ^ n.factorization p) + 1 :=
      Erdos1052R2H2R4H1R1H1R3H1.three_dvd_two_pow_odd_add_one ((hpp.odd_of_ne_two hp2).pow)
    have h3mul : 3 * f p = 2 ^ (p ^ n.factorization p) + 1 := Nat.mul_div_cancel' h3d
    have hd_pow : 2 ^ (p ^ n.factorization p) + 1 ∣ 2 ^ n + 1 :=
      Erdos1052R2H2R4H1R1H1R3H1.two_pow_odd_add_one_dvd hn (Nat.ordProj_dvd n p)
    exact (dvd_mul_left (f p) 3).trans (h3mul ▸ hd_pow)
  have hf_cop : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime (f p) (f q)) := by
    intro p hp q hq hne
    obtain ⟨hpp, hp2, _⟩ := hp_props p hp
    obtain ⟨hqp, hq2, _⟩ := hp_props q hq
    exact Erdos1052R2H2R4H1R1H1R3H1.coprime_prime_pow_quot hpp hqp hp2 hq2 hne
  have hf_ne0 : ∀ p ∈ S, f p ≠ 0 := by
    intro p hp
    obtain ⟨hpp, hp2, _⟩ := hp_props p hp
    have h3d : 3 ∣ 2 ^ (p ^ n.factorization p) + 1 :=
      Erdos1052R2H2R4H1R1H1R3H1.three_dvd_two_pow_odd_add_one ((hpp.odd_of_ne_two hp2).pow)
    have hmul := Nat.mul_div_cancel' h3d
    have hpos : 0 < 2 ^ (p ^ n.factorization p) + 1 := by positivity
    intro h0
    dsimp [f] at h0
    rw [h0, mul_zero] at hmul
    omega
  have hmain_dvd : 3 * ∏ p ∈ S, f p ∣ 2 ^ n + 1 := by
    by_cases h3 : 3 ∈ S
    · rw [← Finset.mul_prod_erase S f h3, ← mul_assoc]
      have h3d : 3 ∣ 2 ^ (3 ^ n.factorization 3) + 1 :=
        Erdos1052R2H2R4H1R1H1R3H1.three_dvd_two_pow_odd_add_one ((by decide : Odd 3).pow)
      have h3f3 : 3 * f 3 = 2 ^ (3 ^ n.factorization 3) + 1 := Nat.mul_div_cancel' h3d
      have h3f3_dvd : 3 * f 3 ∣ 2 ^ n + 1 := by
        rw [h3f3]
        exact Erdos1052R2H2R4H1R1H1R3H1.two_pow_odd_add_one_dvd hn (Nat.ordProj_dvd n 3)
      have herase_dvd : (∏ p ∈ S.erase 3, f p) ∣ 2 ^ n + 1 :=
        Erdos1052R2H2R4H1R1H1R3H1.prod_dvd_of_pairwise_coprime
          (hf_cop.mono (by simp)) (fun p hp => hf_dvd p (Finset.mem_of_mem_erase hp))
      have hcop3 : Nat.Coprime (3 * f 3) (∏ p ∈ S.erase 3, f p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hpS : p ∈ S := Finset.mem_of_mem_erase hp
        obtain ⟨hpp, hp2, _⟩ := hp_props p hpS
        have hc1 : Nat.Coprime 3 (f p) :=
          Nat.prime_three.coprime_iff_not_dvd.mpr
            (Erdos1052R2H2R4H1R1H1R3H1.not_three_dvd_quot_of_ne_three hpp hp2 hp_ne3)
        have hc2 : Nat.Coprime (f 3) (f p) := hf_cop h3 hpS (Ne.symm hp_ne3)
        exact hc1.mul_left hc2
      exact hcop3.mul_dvd_of_dvd_of_dvd h3f3_dvd herase_dvd
    · have hprod_dvd : (∏ p ∈ S, f p) ∣ 2 ^ n + 1 :=
        Erdos1052R2H2R4H1R1H1R3H1.prod_dvd_of_pairwise_coprime hf_cop hf_dvd
      have h3_dvd : 3 ∣ 2 ^ n + 1 := Erdos1052R2H2R4H1R1H1R3H1.three_dvd_two_pow_odd_add_one hn
      have hcop3 : Nat.Coprime 3 (∏ p ∈ S, f p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_ne3 : p ≠ 3 := fun heq => h3 (heq ▸ hp)
        obtain ⟨hpp, hp2, _⟩ := hp_props p hp
        exact Nat.prime_three.coprime_iff_not_dvd.mpr
          (Erdos1052R2H2R4H1R1H1R3H1.not_three_dvd_quot_of_ne_three hpp hp2 hp_ne3)
      exact hcop3.mul_dvd_of_dvd_of_dvd h3_dvd hprod_dvd
  have hle_T := Erdos1052R2H2R4H1R1H1R3H1.T_fac3_dvd hT2 hTstep (by positivity) hmain_dvd
  have hprod_ne0 : (∏ p ∈ S, f p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf_ne0
  rw [map_mul,
    Nat.factorization_mul (Erdos1052R2H2R4H1R1H1R3H1.T_ne_zero hT2 hTstep 3 (by decide))
      (Erdos1052R2H2R4H1R1H1R3H1.T_ne_zero hT2 hTstep _ hprod_ne0),
    Finsupp.add_apply,
    Erdos1052R2H2R4H1R1H1R3H1.T_fac3_prod hT2 hTstep S f hf_ne0] at hle_T
  have h3_ge := Erdos1052R2H2R4H1R1H1R3H1.T_fac3_three hT2 hTstep
  have hsum_ge : (∑ p ∈ S, if p % 3 = 1 then 1 else n.factorization p) ≤
      ∑ p ∈ S, (T (f p)).factorization 3 := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hp2, hge1⟩ := hp_props p hp
    exact Erdos1052R2H2R4H1R1H1R3H1.T_fac3_prime_pow_quot hT2 hTstep hpp hp2 hge1
  omega
