import OMAReductions.R_riemannZeta_simple_prop_lt_R1

-- Reduction riemannZeta.simple_prop_lt.R1.H1.R1 of step riemannZeta.simple_prop_lt.R1.H1
-- Credit: @PastaPastaPasta

namespace OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1

open Filter ZetaZeros

def H1 : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    ((6733736895 / 10 ^ 10 : ℝ) - ε) * (N riemannZeta T (2 * T) : ℝ)
      ≤ Ns riemannZeta T (2 * T)

def H2 : Prop :=
  (149000000 *
      (3 / 2 - (Real.sqrt 2)⁻¹ *
        (Real.cos (Real.sqrt 2)⁻¹ / Real.sin (Real.sqrt 2)⁻¹)) - 99200) /
      148800133 < (6733736895 / 10 ^ 10 : ℝ)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_lt_R1.H1 := by
  intro hcert hnum ε hε
  have hgap : 0 < (6733736895 / 10 ^ 10 : ℝ) -
      ((149000000 *
        (3 / 2 - (Real.sqrt 2)⁻¹ *
          (Real.cos (Real.sqrt 2)⁻¹ / Real.sin (Real.sqrt 2)⁻¹)) - 99200) /
        148800133) := sub_pos.mpr hnum
  let δ : ℝ := ε + ((6733736895 / 10 ^ 10 : ℝ) -
      ((149000000 *
        (3 / 2 - (Real.sqrt 2)⁻¹ *
          (Real.cos (Real.sqrt 2)⁻¹ / Real.sin (Real.sqrt 2)⁻¹)) - 99200) /
        148800133)) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  obtain ⟨T₀, hT₀⟩ := hcert δ hδ
  refine ⟨T₀, fun T hT => ?_⟩
  have hbound := hT₀ T hT
  have hN : 0 ≤ (N riemannZeta T (2 * T) : ℝ) := by positivity
  calc
    (((149000000 *
      (3 / 2 - (Real.sqrt 2)⁻¹ *
        (Real.cos (Real.sqrt 2)⁻¹ / Real.sin (Real.sqrt 2)⁻¹)) - 99200) /
      148800133 - ε) * (N riemannZeta T (2 * T) : ℝ))
        ≤ ((6733736895 / 10 ^ 10 : ℝ) - δ) *
          (N riemannZeta T (2 * T) : ℝ) := by
            have hcoeff :
                ((149000000 *
                  (3 / 2 - (Real.sqrt 2)⁻¹ *
                    (Real.cos (Real.sqrt 2)⁻¹ / Real.sin (Real.sqrt 2)⁻¹)) - 99200) /
                  148800133 - ε) ≤ (6733736895 / 10 ^ 10 : ℝ) - δ := by
              dsimp [δ]
              linarith
            exact mul_le_mul_of_nonneg_right hcoeff hN
    _ ≤ Ns riemannZeta T (2 * T) := hbound

end OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1
