/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilConeDimension
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzGeometricTraitFibre
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveFibre
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonCompleteIntersectionConnected
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.KrullDimension

/-! The fibres of Katz's original relative Proj at arbitrary geometric parameters,
including the geometric generic point of the completed trait. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MvPolynomial
namespace DimensionGrowth.Katz.ProjectivePencil
set_option quotPrecheck false
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {M r : ℕ} (F : ProjectivePencil k M r)

@[expose] def pencilEquations : Fin (r+1) → Poly (Polynomial k) (M+1) :=
  Fin.snoc (fun j ↦ map Polynomial.C (F.equations j)) F.memberEquation

@[expose] def pencilDegrees : Fin (r+1) → ℕ := Fin.snoc (fun j ↦ (F.homogeneous j).choose) F.degree

theorem pencilEquations_homogeneous (i : Fin (r+1)) : (F.pencilEquations i).IsHomogeneous (F.pencilDegrees i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  all_goals simp only [pencilEquations,pencilDegrees,Fin.snoc_last,Fin.snoc_castSucc]
  · exact (F.homH.map _).sub ((F.homD.map _).C_mul _)
  · exact (F.homogeneous j).choose_spec.map _

theorem pencilEquations_ideal : Marmon.equationsIdeal (Polynomial k) F.pencilEquations F.pencilDegrees
    F.pencilEquations_homogeneous = F.ideal := by
  apply HomogeneousIdeal.toIdeal_injective
  change Ideal.span (Set.range (Fin.snoc _ _)) = _
  rw [Fin.range_snoc]
  rfl

variable {E : Type} [Field E] (h : Polynomial k →+* E)
local notation "forms" => (fun j ↦ map h (F.pencilEquations j))
local notation "I" => Marmon.equationsIdeal E forms F.pencilDegrees (fun j ↦ (F.pencilEquations_homogeneous j).map _)

/-- Specialization of the relative Proj is the Proj defined by the mapped
equations as a scheme, with the original multiplicities. -/
def pencilFibreIso : AlgebraicGeometry.Proj (quotientPieces (I)) ≅ pullback F.projection (Spec.map (CommRingCat.ofHom h)) := by
  let := h.toAlgebra
  let R := Polynomial k
  let target (J : HomogeneousIdeal (homogeneousSubmodule (Fin (M+1)) R)) :=
    pullback (Proj.toSpecZero (quotientPieces J) ≫ Spec.map (CommRingCat.ofHom (algebraMap R ((quotientPieces J) 0))))
      (Spec.map (CommRingCat.ofHom h))
  let square := Marmon.fibreBaseProjection_isPullback (S := E) F.pencilEquations F.pencilDegrees F.pencilEquations_homogeneous
  exact square.isoPullback ≪≫ eqToIso (congrArg target F.pencilEquations_ideal)

variable [IsAlgClosed E]

/-- A dimension bound on the cones at algebraic parameters controls each
geometric projective fibre, including over extension fields of positive transcendence degree. -/
theorem pencilFibre_dimension (d : ℕ) (bounds : ∀ z : Alg k, affineDim
    {x | ∀ j, eval₂ (Polynomial.eval₂RingHom (algebraMap k (Alg k)) z) x (F.pencilEquations j) = 0} ≤ ↑(d+1))
    (s : Spec (.of E) ⟶ Spec (.of (Polynomial k))) : topologicalKrullDim (pullback F.projection s : Scheme.{0}) ≤ d := by
  let φ : Polynomial k →+* E := (Spec.preimage s).hom
  let e := F.pencilFibreIso φ ≪≫ pullback.congrHom rfl (Spec.map_preimage s)
  rw [← e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have upper := coneDimension_geometricParameter F.pencilEquations (d+1) bounds φ
  have dim := Proj.topologicalKrullDim_add_one_le_ringKrullDim
    (quotientPieces (Marmon.equationsIdeal E (fun j ↦ map φ (F.pencilEquations j)) F.pencilDegrees
      (fun j ↦ (F.pencilEquations_homogeneous j).map _)))
  change _ ≤ ringKrullDim (Poly E (M+1) ⧸ Ideal.span (Set.range fun j ↦ map φ (F.pencilEquations j))) at dim
  rw [Marmon.equationsDimension] at dim
  simp only [Marmon.locus,eval_map] at dim
  have le := dim.trans upper
  have cancel (m : WithBot ℕ∞) (cap : m + 1 ≤ ↑(d+1)) : m ≤ d := by
    cases m with
    | bot => exact bot_le
    | coe m =>
      cases m with
      | top =>
        have bad : (⊤ : ℕ∞) + 1 ≤ (d+1 : ℕ) := by exact_mod_cast cap
        exact ((ENat.natCast_ne_top (d+1)) (top_le_iff.mp ((le_self_add : (⊤ : ℕ∞) ≤ ⊤ + 1).trans bad))).elim
      | coe m => exact_mod_cast (show m ≤ d by exact Nat.le_of_succ_le_succ (by exact_mod_cast cap))
  exact cancel _ le

omit [Field E] [IsAlgClosed E] in
/-- The same projective bound on the iterated pullback used in nearby cycles. -/
theorem pencilTraitGeneric_dimension (t : Alg k) (d : ℕ) (bounds : ∀ z : Alg k, affineDim
    {x | ∀ j, eval₂ (Polynomial.eval₂RingHom (algebraMap k (Alg k)) z) x (F.pencilEquations j) = 0} ≤ ↑(d+1)) :
    topologicalKrullDim (pullback (traitGenericParameter (Ω := Alg k)).hom
      (pullback.snd F.projection (trait (k := k) t)) : Scheme.{0}) ≤ d := by
  let η := (traitGenericParameter (Ω := Alg k)).hom
  let π := trait (k := k) t
  let square := (IsPullback.of_hasPullback η (pullback.snd F.projection π)).flip.paste_horiz
    (IsPullback.of_hasPullback F.projection π)
  exact square.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans_le
    (F.pencilFibre_dimension d bounds (η ≫ π))

end DimensionGrowth.Katz.ProjectivePencil
