/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAffineIncidenceChart

/-! The original affine quadric-cubic is the standard open in the total
proper pencil. The open immersion carries the pencil projection to the
linear phase as a morphism of schemes. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace DimensionGrowth.Katz.ProjectivePencil
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {n r : ℕ} (P : ProjectivePencil k n r)
local notation "z" j:arg => Ideal.Quotient.mk P.ideal.toIdeal (X j)

theorem projectiveCoordinate_degree (j : Fin (n+1)) : (z j) ∈ P.grading 1 :=
  ⟨X j,isHomogeneous_X _ _,rfl⟩

def projectiveChartNormalization (j : Fin (n+1)) :
    Away P.grading (z j) ≃ₐ[Polynomial k]
      (Poly (Polynomial k) (n+1) ⧸ Ideal.span (Set.range (Fin.snoc P.pencilEquations (X j-1)))) := by
  change Away (quotientPieces P.ideal) (Ideal.Quotient.mk P.ideal.toIdeal (X j)) ≃ₐ[Polynomial k] _
  rw [← P.pencilEquations_ideal]
  exact Marmon.normalizedChartEquiv P.pencilEquations P.pencilDegrees P.pencilEquations_homogeneous j

variable (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
local notation "family" => quadricCubic Q F v hq hf
local notation "last" => Fin.last n
local notation "coord" => Ideal.Quotient.mk (family).ideal.toIdeal (X (last))
local notation "J" => AffineIncidence.normalizedIdeal Q F v
local notation "R" => Poly k n ⧸ affineChartIdeal Q F
local notation "π" => Ideal.Quotient.mk (affineChartIdeal Q F)
local notation "deg" => projectiveCoordinate_degree (family) (last)

private theorem graphIdeal :
    Ideal.span (Set.range (Fin.snoc (family).pencilEquations (X (last)-1))) = J := by
  simp only [pencilEquations,Fin.range_snoc,quadricCubic,memberEquation,AffineIncidence.normalizedIdeal,
    AffineIncidence.sectionInclusion,RingHom.comp_apply,map_X]
  congr 1
  ext p
  simp only [Set.mem_insert_iff,Set.mem_range,Fin.exists_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Set.mem_singleton_iff,IsEmpty.exists_iff,or_false]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

private def graphNormalization : Away (family).grading (coord) ≃ₐ[Polynomial k] (Poly (Polynomial k) (n+1) ⧸ J) :=
  ((family).projectiveChartNormalization (last)).trans (Ideal.quotientEquivAlgOfEq (Polynomial k) (graphIdeal Q F v hq hf))

@[no_expose] def affineChartRingEquiv : Away (family).grading (coord) ≃+* (R) :=
  (graphNormalization Q F v hq hf).toRingEquiv.trans (AffineIncidence.chartEquiv Q F v)
local notation "e" => affineChartRingEquiv Q F v hq hf

theorem affineChartRingEquiv_base (p : Polynomial k) :
    (e) (algebraMap (Polynomial k) _ p) = (π) (Polynomial.eval₂ C (linForm v) p) := by
  change AffineIncidence.chartEquiv Q F v ((graphNormalization Q F v hq hf) (algebraMap (Polynomial k) _ p)) = _
  rw [AlgEquiv.commutes]
  change AffineIncidence.chartEquiv Q F v (Ideal.Quotient.mk (J) (C p)) = _
  rw [AffineIncidence.chartEquiv_mk]
  exact congrArg (π) (eval₂_C ..)

def affineChartOpenImmersion : Spec (.of (R)) ⟶ (family).totalSpace :=
  Spec.map (e).toCommRingCatIso.hom ≫ Proj.awayι (family).grading (coord) (deg) Nat.zero_lt_one
local notation "u" => affineChartOpenImmersion Q F v hq hf

instance : IsOpenImmersion (u) := by unfold affineChartOpenImmersion; infer_instance

theorem affineChartOpenImmersion_range : (u).opensRange = Proj.basicOpen (family).grading (coord) :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι ..)

theorem affineChartOpenImmersion_phase :
    (u) ≫ (family).projection = Spec.map (CommRingCat.ofHom ((π).comp (Polynomial.eval₂RingHom C (linForm v)))) := by
  unfold affineChartOpenImmersion projection
  rw [Category.assoc,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (affineChartRingEquiv_base Q F v hq hf)

end DimensionGrowth.Katz.ProjectivePencil
