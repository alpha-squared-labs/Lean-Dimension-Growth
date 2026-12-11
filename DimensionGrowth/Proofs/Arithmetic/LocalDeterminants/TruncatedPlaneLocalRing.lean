/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
public import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Tactic

/-! The truncated local algebra at a point of a plane curve, including
singular points in arbitrary characteristic. The initial homogeneous
equation controls the number of generators in each congruence class. -/

@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

variable {k R : Type} [Field k] [CommRing R] {n : ℕ}

/-- Taylor truncation gives representatives in total degree at most t
for the quotient by the (t+1)-st power of the variable ideal. This
also holds over the unlocalized coefficient ring. -/
theorem truncatedPolynomial_representative (t : ℕ) (F : Poly R n) :
    ∃ G : restrictTotalDegree (Fin n) R t, F-G.val ∈ idealOfVars (Fin n) R ^ (t+1) := by
  let G : Poly R n := AddMonoidAlgebra.ofCoeff (F.coeff.filter (fun s ↦ s.degree ≤ t))
  have coeff (s : Fin n →₀ ℕ) : G.coeff s = if s.degree≤t then F.coeff s else 0 := by
    simp [G,Finsupp.filter_apply]
  have deg : G.totalDegree≤t := by
    apply Finset.sup_le
    intro s hs
    change s.degree≤t
    by_contra high
    exact mem_support_iff.mp hs (by simp [coeff,high])
  refine ⟨⟨G,(mem_restrictTotalDegree ..).mpr deg⟩,(mem_pow_idealOfVars_iff' ..).mpr ?_⟩
  intro s hs
  simp [coeff,Nat.lt_succ_iff.mp hs]

/-- The truncated polynomial algebra in the original variables has the
monomials through degree t as an actual basis. -/
def truncatedPolynomialEquiv (R : Type) [CommRing R] (n t : ℕ) :
    restrictTotalDegree (Fin n) R t ≃ₗ[R] (Poly R n ⧸ idealOfVars (Fin n) R^(t+1)) :=
  let J := idealOfVars (Fin n) R^(t+1)
  let π := (Ideal.Quotient.mkₐ R J).toLinearMap.comp (restrictTotalDegree (Fin n) R t).subtype
  LinearEquiv.ofBijective π <| by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro F inKer
      have vanish := (mem_pow_idealOfVars_iff' (t+1) F.val).mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (show Ideal.Quotient.mk J F.val=0 from inKer))
      change F=0
      apply Subtype.ext
      ext s
      by_cases near : s.degree<t+1
      · exact vanish s near
      · have upper := (mem_restrictTotalDegree ..).mp F.property
        by_contra bad
        have inside : s ∈ F.val.support := mem_support_iff.mpr bad
        exact near (Nat.lt_succ_of_le ((le_totalDegree inside).trans upper))
    · intro a
      obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨G,eq⟩ := truncatedPolynomial_representative t F
      exact ⟨G,(Ideal.Quotient.eq.mpr eq).symm⟩

private theorem lowestForm_remainder {F : Poly k n} {m : ℕ}
    (order : F∈idealOfVars (Fin n) k^m) :
    F-homogeneousComponent m F ∈ idealOfVars (Fin n) k^(m+1) := by
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro s low
  by_cases eq : s.degree=m
  · simp only [AddMonoidAlgebra.coeff_sub_apply,coeff_homogeneousComponent,eq,ite_true,sub_self]
  · have zero := (mem_pow_idealOfVars_iff' ..).mp order s (by omega)
    simp [coeff_homogeneousComponent,zero]

private theorem form_mem_variablePower {F : Poly k n} {m : ℕ} (hom : F.IsHomogeneous m) :
    F∈idealOfVars (Fin n) k^m :=
  (mem_pow_idealOfVars_iff' ..).mpr fun _ low ↦ hom.coeff_eq_zero low.ne

private theorem nonzeroForm_exactOrder {F : Poly k n} {m : ℕ} (hom : F.IsHomogeneous m) (nz : F≠0) :
    F∉idealOfVars (Fin n) k^(m+1) := by
  obtain ⟨s,occurs⟩ := exists_coeff_ne_zero nz
  have deg : s.degree=m := by rw [Finsupp.degree_eq_weight_one]; exact hom occurs
  exact fun mem ↦ occurs ((mem_pow_idealOfVars_iff' ..).mp mem _ (by omega))

/-- The orders of the initial forms add in the polynomial ring over a
field. In particular no high-order relation can kill a low-degree
multiple of the local equation unless that multiplier is zero. -/
theorem variableOrder_mul_detect {F G : Poly k n} {m t : ℕ}
    (order : F∈idealOfVars (Fin n) k^m) (exactOrder : F∉idealOfVars (Fin n) k^(m+1))
    (ng : G≠0) (low : G.totalDegree+m ≤ t) : F*G∉idealOfVars (Fin n) k^(t+1) := by
  let I := idealOfVars (Fin n) k
  obtain ⟨s,hs,minimum⟩ := G.support.exists_min_image (fun s ↦ s.degree) (support_nonempty.mpr ng)
  let r := s.degree
  have ordG : G∈I^r := (mem_pow_idealOfVars_iff ..).mpr minimum
  let A := homogeneousComponent m F
  let B := homogeneousComponent r G
  have remF : F-A∈I^(m+1) := lowestForm_remainder order
  have remG : G-B∈I^(r+1) := lowestForm_remainder ordG
  have na : A≠0 := fun z ↦ exactOrder (by simpa only [z,sub_zero] using remF)
  have nb : B≠0 := by
    intro zero
    have coeff := congrArg (fun f : Poly k n ↦ f.coeff s) zero
    exact mem_support_iff.mp hs (by simpa [B,r,coeff_homogeneousComponent] using coeff)
  have homA := homogeneousComponent_isHomogeneous m F
  have homB := homogeneousComponent_isHomogeneous r G
  have first : (F-A)*G∈I^(m+r+1) := by
    rw [show m+r+1=m+1+r by omega,pow_add]; exact Ideal.mul_mem_mul remF ordG
  have second : A*(G-B)∈I^(m+r+1) := by
    rw [show m+r+1=m+(r+1) by omega,pow_add]; exact Ideal.mul_mem_mul (form_mem_variablePower homA) remG
  have rem : F*G-A*B∈I^(m+r+1) := by
    rw [show F*G-A*B=(F-A)*G+A*(G-B) by ring]
    exact (I^_).add_mem first second
  intro high
  have hr : r≤G.totalDegree := le_totalDegree hs
  have inside : F*G∈I^(m+r+1) := Ideal.pow_le_pow_right (by omega) high
  have ab : A*B∈I^(m+r+1) := by simpa only [sub_sub_cancel] using (I^_).sub_mem inside rem
  exact nonzeroForm_exactOrder (homA.mul homB) (mul_ne_zero na nb) ab

end DimensionGrowth
