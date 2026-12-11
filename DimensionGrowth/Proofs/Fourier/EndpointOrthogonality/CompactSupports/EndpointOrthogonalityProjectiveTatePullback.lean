/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityKummerLineTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCartierPullbackDegree

/-! Every scheme automorphism of the geometric projective line preserves its
Kummer fundamental class. The pullback is the actual pullback in étale cohomology. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {X : Scheme.{0}} (a : X ≅ X) (m : ℕ)
local notation "r" => isoRestriction a Ab
local notation "c" => isoRestrictionConstant a Ab (AddCommGrpCat.of (ULift.{0} ℤ))
local notation "S" => smallKummerComplex X m

/-- Comparison of Kummer sequences under the change of étale neighbourhoods
induced by an automorphism, in all three terms. -/
def kummerDeckComparison : (S).map (r) ⟶ S where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by
    rw [Category.id_comp,Category.comp_id]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    ext x
    exact (Scheme.muToGm_app_apply X m ((Scheme.Etale.forget X).obj U.unop) x).trans
      (Scheme.muToGm_app_apply X m ((Scheme.Etale.forget X).obj ((openSite a.hom).obj U.unop)) x).symm
  comm₂₃ := by
    rw [Category.id_comp,Category.comp_id]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    ext x
    exact (Scheme.powHom_app_apply X m ((Scheme.Etale.forget X).obj U.unop) x).trans
      (Scheme.powHom_app_apply X m ((Scheme.Etale.forget X).obj ((openSite a.hom).obj U.unop)) x).symm

variable (pos : 0 < m) (unit : IsUnit (m : Γ(X,⊤)))
local notation "short" => smallKummer_shortExact X m pos unit

/-- Pullback of the Chern class of a line bundle is the Chern class of its pullback. -/
theorem kummerDeck_chern (z : Sheaf.H.{0} (etaleUnits X) 1) :
    Sheaf.H.pullback (r) (c) (etaleRoots X m) 2 (Sheaf.H.δ short 1 2 rfl z) =
      Sheaf.H.δ short 1 2 rfl (etaleUnitsDeckPullback a 1 z) := by
  have h := Sheaf.H.map_pullback_δ (r) (c) short short (kummerDeckComparison a m) 1 2 rfl z
  change Sheaf.H.map (𝟙 _) 2 _ = Sheaf.H.δ short 1 2 rfl (Sheaf.H.map (𝟙 _) 1 _) at h
  exact (Sheaf.H.map_id_apply _).symm.trans
    (h.trans (congrArg (Sheaf.H.δ short 1 2 rfl) (Sheaf.H.map_id_apply _)))

attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "deg" => etalePicardDegreeEquiv K
local instance (priority := 3000) : IsIntegral P := lineIntegral K
local instance (priority := 3000) : IsProper (lineBase K) := lineProper K
local instance (priority := 3000) : SmoothOfRelativeDimension 1 (lineBase K) := lineSmooth K
local instance (priority := 3000) : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
private theorem quasiCompactOfProper {W Y : Scheme} (u : W ⟶ Y) [IsProper u] : QuasiCompact u := inferInstance
local instance (priority := 3000) : QuasiCompact (lineBase K) := quasiCompactOfProper (lineBase K)
local instance : IsNoetherian P := by
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
  exact {}

/-- The degree of an actual étale Picard class on the projective line is
preserved even when the automorphism acts on the ground field. -/
theorem projectiveLinePicardDeck_degree (v : P ≅ P) (w : Sheaf.H.{0} (etaleUnits P) 1) :
    (deg) (etaleUnitsDeckPullback v 1 w) = (deg) w := by
  obtain ⟨z,hz⟩ := (etaleCartierPicardEquiv P).surjective w
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (principalEtaleCartierDivisor P).range z
  have b := (etaleCartierPicardEquiv_mk P d).symm.trans hz
  rw [← b,etaleUnitsDeckPullback_cartierClass,etalePicardDegreeEquiv_divisor,etalePicardDegreeEquiv_divisor]
  exact smoothCartierDeck_degree (lineBase K) (lineDimension K) v d

variable (nz : (m : K) ≠ 0)
local notation "F" => etaleRoots P m
local notation "tr" => projectiveLineKummerTrace K m pos nz
local notation "unitC" => isoRestrictionConstant

/-- The trace of the actual geometric deck pullback in degree two equals the
original trace for every invertible order. -/
theorem projectiveLineKummerTrace_pullback (v : P ≅ P) (w : Sheaf.H.{0} (F) 2) :
    (tr) (Sheaf.H.pullback (isoRestriction v Ab) (unitC v Ab (AddCommGrpCat.of (ULift.{0} ℤ))) (F) 2 w) = (tr) w := by
  obtain ⟨z,rfl⟩ := smallKummer_boundary_surjective P m pos (lineOrderUnit K m nz)
    (fun x _ ↦ (projectiveLineBrauer_zero K).elim x 0) w
  rw [kummerDeck_chern v m pos (lineOrderUnit K m nz),projectiveLineKummerTrace_chern,projectiveLineKummerTrace_chern,projectiveLinePicardDeck_degree]

end DimensionGrowth.EndpointOrthogonality
