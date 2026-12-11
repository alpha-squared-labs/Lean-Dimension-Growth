/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceBaseDifferential
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.PolynomialMapImageDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! The remaining sharp estimate of the single-line count with surface image, expressed in the
original variables using its two geometric image equations. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

namespace NormalForms
variable {k : Type} [Field k]

/-- Three independent combinations of the four original outputs are
the complete binary square, up to a common nonzero scalar. -/
def hasBinarySquareOutputs (M : NormalForms k 4 4) : Prop :=
  ∃ (c : Fin 3 → Vec k 4) (s : k) (a b : Poly k 4),LinearIndependent k c ∧ s≠0 ∧
    a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧
    let Q := Fintype.linearCombination k M.outputs ∘ c
    Q 0=C s*a^2 ∧ Q 1=C s*a*b ∧ Q 2=C s*b^2

/-- The quadric cone and transverse ternary surface alternatives, on
the same presentation as the single base line. -/
def singleLineSurfaceShapes (M : NormalForms k 4 4) : Prop :=
  singleLine M.base ∧ ∃ (d : ℕ) (P : Poly k 4),P.IsHomogeneous d ∧ Irreducible P ∧
    RingHom.ker (aeval (R:=k) M.outputs).toRingHom=Ideal.span {P} ∧
    ((d=2 ∧ (quadricHessian k 4 P).rank=3 ∧ M.hasBinarySquareOutputs) ∨
     (d=3 ∧ ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (Q : Fin 4 → Poly k 3),
       LinearIndependent k Q ∧ (∀ i,(Q i).IsHomogeneous 2) ∧
       (∀ z i,M.mapValue z i=eval (Fin.tail (e z)) (Q i)) ∧
       (∀ y,(∀ i,eval y (Q i)=0) ↔ y 0=0 ∧ y 1=0) ∧ (jacobian Q (Pi.single 2 1)).rank=2))

end NormalForms

theorem singleLineSurfaceShapes_iff {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (M : NormalForms k 4 4) :
    M.singleLineSurfaceShapes ↔ singleLine M.base ∧ affineDim (Set.range M.mapValue)=3 := by
  constructor
  · rintro ⟨line,d,P,_,irr,ideal,_⟩
    have rel : aeval M.outputs P=0 := by
      change P∈RingHom.ker (aeval (R:=k) M.outputs).toRingHom
      rw [ideal];exact Ideal.subset_span (Set.mem_singleton _)
    have subset : Set.range M.mapValue⊆{z | eval z P=0} := by
      rintro z ⟨x,rfl⟩
      have eq := congrArg (aeval (R:=k) x) rel
      rwa [comp_aeval_apply,map_zero] at eq
    have cap := (affineDim_mono subset).trans (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=3) irr.ne_zero))
    obtain ⟨g,ng,rank⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent (by decide)
    obtain ⟨x,hx⟩ : ∃ x : Vec k 4,eval x g≠0 := by
      by_contra! all
      exact ng (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
    exact ⟨line,polynomialImage_dimension_of_jacobian M.outputs
      (polynomialImage_rank_le _ (dimAtMost_of_affineDim_le _ cap)) ⟨x,rank x hx⟩⟩
  rintro ⟨line,surface⟩
  obtain ⟨d,P,hom,irr,ideal,_,cases⟩ := singleLine_surface_shapes M line surface
  refine ⟨line,d,P,hom,irr,ideal,?_⟩
  rcases cases with ⟨rfl,rank,cone⟩|⟨rfl,e,Q,ind,quad,read,base⟩
  · refine Or.inl ⟨rfl,rank,?_⟩
    unfold NormalForms.noConeRelation at cone
    push Not at cone
    obtain ⟨c,li,rel⟩ := cone
    let Q := Fintype.linearCombination k M.outputs ∘ c
    have ind : LinearIndependent k Q := li.map' _ (LinearMap.ker_eq_bot.mpr M.independent.fintypeLinearCombination_injective)
    have quad (i) : (Q i).IsHomogeneous 2 := by
      change (∑ j,c i j • M.outputs j).IsHomogeneous 2
      exact (homogeneousSubmodule (Fin 4) k 2).sum_mem fun j _ ↦ (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic j)
    obtain ⟨s,a,b,ns,ha,hb,h₀,h₁,h₂⟩ := threeQuadrics_coneFactors Q quad ind (Classical.byContradiction rel)
    exact ⟨c,s,a,b,li,ns,ha,hb,h₀,h₁,h₂⟩
  · exact Or.inr ⟨rfl,e,Q,ind,quad,read,base,singleLine_cubic_ternaryBaseDifferential M line e Q quad read base hom irr.ne_zero ideal⟩

/-- Assuming its original parents `Claim.lineAndIsolatedPoints` and `Claim.fiveOutputsOneLine`,
`Claim.singleLineSurfaceImage` is equivalent to the sharp count for the two explicit four-output
surface shapes. -/
theorem singleLineSurfaceImage_iff_surfaceShapes (finite : Claim.lineAndIsolatedPoints) (five : Claim.fiveOutputsOneLine) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineSurfaceShapes) := by
  rw [singleLineSurfaceImage_iff_fourSharp finite five]
  constructor
  · intro h K _ _ n
    obtain ⟨C,hC,count⟩ := h K n
    exact ⟨C,hC,fun F geo B two ⟨cod,M,pres,shape⟩ ↦ count F geo B two ⟨cod,M,pres,(singleLineSurfaceShapes_iff M).mp shape⟩⟩
  intro h K _ _ n
  obtain ⟨C,hC,count⟩ := h K n
  exact ⟨C,hC,fun F geo B two ⟨cod,M,pres,line,surface⟩ ↦ count F geo B two ⟨cod,M,pres,(singleLineSurfaceShapes_iff M).mpr ⟨line,surface⟩⟩⟩

end DimensionGrowth
