import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
This reduction separates the valuation classification from four independent
leaves.  H1 is the finite sieve and source-forest classification.  H2 and H3
bound the exact 2-adic valuation classes 20 and 24.  H4 bounds the remaining
2^33-divisible source-forest branch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    1048576 ∣ padicValNat 2 n →
    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 ∨
      padicValNat 2 n % 2 ^ 25 = 2 ^ 24 ∨
      2 ^ 33 ∣ padicValNat 2 n

def H2 : Prop :=
  ∃ A20 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 →
    padicValNat 2 n ≤ A20

def H3 : Prop :=
  ∃ A24 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    padicValNat 2 n % 2 ^ 25 = 2 ^ 24 →
    padicValNat 2 n ≤ A24

def H4 : Prop :=
  ∃ A33 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A33

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro hclass h20 h24 h33
  obtain ⟨A20, hb20⟩ := h20
  obtain ⟨A24, hb24⟩ := h24
  obtain ⟨A33, hb33⟩ := h33
  refine ⟨max A20 (max A24 A33), ?_⟩
  intro n hn hp h3 hd
  rcases hclass n hn hp h3 hd with h20' | h24' | h33'
  · exact (hb20 n hn hp h3 h20').trans (le_max_left _ _)
  · exact (hb24 n hn hp h3 h24').trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hb33 n hn hp h3 h33').trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R2

