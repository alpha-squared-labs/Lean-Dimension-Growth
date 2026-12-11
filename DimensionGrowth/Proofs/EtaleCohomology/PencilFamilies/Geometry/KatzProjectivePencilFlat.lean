/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzProjectivePencil
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilGeometricFlat
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Katz, Lemma 9. Compare the homogeneous coordinate ring of the
proper pencil with the single equation H − T D over the coordinate
ring of X. This lets the geometric nonzerodivisor criterion give
flatness of the projective family itself. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Polynomial TensorProduct
namespace DimensionGrowth.Katz.ProjectivePencil
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n r : ℕ} (F : ProjectivePencil k n r)
local notation "P" => MvPolynomial (Fin (n+1)) k
local notation "B" => MvPolynomial (Fin (n+1)) k[X]

def fixedIdeal : Ideal P := Ideal.span (Set.range F.equations)
abbrev fixedRing := P ⧸ F.fixedIdeal
local notation "π" => Ideal.Quotient.mk F.fixedIdeal

def relativeEquation : F.fixedRing[X] := Polynomial.C (π F.H) - Polynomial.X * Polynomial.C (π F.D)

private def swap : B ≃ₐ[k] P[X] :=
  (optionEquivRight k (Fin (n+1))).symm.trans (optionEquivLeft k (Fin (n+1)))

private theorem swap_X (j : Fin (n+1)) : swap (k:=k) (X j) = Polynomial.C (X j) := by
  unfold swap
  rw [AlgEquiv.trans_apply,← optionEquivRight_X_some k (Fin (n+1)) j,AlgEquiv.symm_apply_apply,
    optionEquivLeft_X_some]

private theorem swap_CX : swap (n:=n) (C (Polynomial.X : k[X])) = Polynomial.X := by
  unfold swap
  rw [AlgEquiv.trans_apply,← optionEquivRight_X_none k (Fin (n+1)),AlgEquiv.symm_apply_apply,optionEquivLeft_X_none]

private theorem swap_C (a : k[X]) : swap (n:=n) (C a) = a.map (C : k →+* P) := by
  have h : (swap (n:=n)).toRingHom.comp C = Polynomial.mapRingHom (C : k →+* P) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [Polynomial.coe_mapRingHom,Polynomial.map_C,RingHom.comp_apply]
      exact (swap (n:=n) (k:=k)).commutes c
    · simpa using (swap_CX (k:=k) (n:=n))
  exact DFunLike.congr_fun h a

private theorem swap_map (a : P) : swap (map Polynomial.C a) = Polynomial.C a := by
  have h : (swap (n:=n)).toRingHom.comp (map Polynomial.C) = (Polynomial.C : P →+* P[X]) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,map_C]
      exact (swap (n:=n) (k:=k)).commutes c
    · intro j
      simpa using (swap_X (k:=k) j)
  exact DFunLike.congr_fun h a

private def toParameter : B →+* F.fixedRing[X] :=
  (Polynomial.mapRingHom π).comp swap.toRingHom

private theorem parameterIdeal_comap :
    (Ideal.span {F.relativeEquation}).comap F.toParameter = F.ideal.toIdeal := by
  let s := (swap (n:=n) (k:=k)).toRingEquiv
  let h := Polynomial.mapRingHom π
  let eqn := (Polynomial.C F.H - Polynomial.X * Polynomial.C F.D : P[X])
  have heqn : h eqn = F.relativeEquation := by simp [h,eqn,relativeEquation]
  have onto : Function.Surjective h := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hin : (Ideal.span {F.relativeEquation}).comap h =
      Ideal.span {eqn} ⊔ F.fixedIdeal.map Polynomial.C := by
    rw [←heqn,←Set.image_singleton,←Ideal.map_span,Ideal.comap_map_of_surjective _ onto,
      ←RingHom.ker_eq_comap_bot,Polynomial.ker_mapRingHom,Ideal.mk_ker]
  change ((Ideal.span {F.relativeEquation}).comap h).comap s.toRingHom = _
  have image : F.ideal.toIdeal.map s.toRingHom = Ideal.span {eqn} ⊔ F.fixedIdeal.map Polynomial.C := by
    change (Ideal.span _).map s.toRingHom = _
    rw [Ideal.map_span,Set.image_insert_eq,← Set.range_comp,Ideal.span_insert,fixedIdeal,
      Ideal.map_span,← Set.range_comp]
    change Ideal.span {swap F.memberEquation} ⊔
      Ideal.span (Set.range fun j ↦ swap (map Polynomial.C (F.equations j))) = _
    simp only [memberEquation,map_sub,map_mul,swap_map,swap_CX,eqn,Function.comp_def]
  rw [hin,←image]
  exact Ideal.comap_map_of_bijective s.toRingHom s.bijective

abbrev incidenceIdeal : Ideal F.fixedRing[X] := Ideal.span {F.relativeEquation}

instance : F.incidenceIdeal.IsTwoSided := ⟨fun a hx ↦ mul_comm a _ ▸ F.incidenceIdeal.smul_mem a hx⟩

/-- The full graded coordinate ring of the incidence family, as an
ordinary ring, is obtained by adjoining T to the fixed coordinate ring
and imposing the single pencil equation. -/
@[no_expose] def parameterRingEquiv : (B ⧸ F.ideal.toIdeal) ≃+*
    (F.fixedRing[X] ⧸ F.incidenceIdeal) := by
  let J := F.incidenceIdeal
  let v := Ideal.quotientMap J F.toParameter F.parameterIdeal_comap.ge
  apply RingEquiv.ofBijective v
  refine ⟨Ideal.quotientMap_injective' F.parameterIdeal_comap.le,?_⟩
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨q,hq⟩ := (Polynomial.map_surjective (R := P) π Ideal.Quotient.mk_surjective) p
  exact ⟨Ideal.Quotient.mk _ (swap.symm q),by
    change Ideal.Quotient.mk J (Polynomial.map π (swap (swap.symm q))) = _
    rw [AlgEquiv.apply_symm_apply,hq]⟩

theorem parameterRingEquiv_coordinate (i : Fin (n+1)) :
    F.parameterRingEquiv (Ideal.Quotient.mk F.ideal.toIdeal (X i)) = Ideal.Quotient.mk F.incidenceIdeal
      (Polynomial.C (π (X i))) := by
  change Ideal.Quotient.mk F.incidenceIdeal (Polynomial.map π (swap (X i))) = _
  rw [swap_X,Polynomial.map_C]

theorem parameterRingEquiv_scalar (p : k[X]) :
    F.parameterRingEquiv (Ideal.Quotient.mk F.ideal.toIdeal (C p)) = parameterProjection (k:=k) F.relativeEquation p := by
  change Ideal.Quotient.mk F.incidenceIdeal (Polynomial.map π (swap (C p))) = _
  rw [swap_C,Polynomial.map_map]
  rfl

/-- The geometric regularity criterion in the original fixed coordinate
ring descends to flatness of the specified proper projective morphism. -/
theorem projection_flat {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (regular : ∀ t : Ω, (F.relativeEquation.map (Algebra.TensorProduct.includeRight :
      F.fixedRing →ₐ[k] Ω ⊗[k] F.fixedRing).toRingHom).eval (algebraMap Ω _ t) ∈ nonZeroDivisors _) :
    Flat F.projection := by
  let f := parameterProjection (k:=k) F.relativeEquation
  have flat : f.Flat := parameterProjection_flat_of_geometric_fibres _ regular
  apply proj_flat_of_cone_flat
  let base := (algebraMap (F.grading 0) (B ⧸ F.ideal.toIdeal)).comp
    (algebraMap k[X] (F.grading 0))
  change @RingHom.Flat k[X] (B ⧸ F.ideal.toIdeal) _ _ base
  let := base.toAlgebra
  apply Module.Flat.flat_iff_algebraMap_mem_nonZeroDivisors_of_isBezout.mpr
  intro a ha
  have square : F.parameterRingEquiv (base a) = f a := F.parameterRingEquiv_scalar a
  apply mem_nonZeroDivisors_of_injective (f := F.parameterRingEquiv.toRingHom) F.parameterRingEquiv.injective
  change F.parameterRingEquiv (base a) ∈ _
  rw [square]
  exact flat.map_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)

end DimensionGrowth.Katz.ProjectivePencil
