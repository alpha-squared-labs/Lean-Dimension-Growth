/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineTateFrobenius
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityTateCoefficientFrobenius

/-! The untwisted geometric free line has a cyclic top compact group. Over a
finite field, its actual geometric Frobenius pullback on that group is
multiplication by the cardinality of the ground field. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine FixedSquareEllipticOpen
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable (K : Type) [Field K] [IsAlgClosed K] (m : ℕ)
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "Z" => AddCommGrpCat.of (ZMod m)
local notation "j" => parameterLineChart K
local notation "const" => (constantSheaf (P).smallEtaleTopology Ab).obj (Z)

/-- The ordinary constant-coefficient group for the standard compactification. -/
abbrev affineLineConstantGroup (d : ℕ) := compactCohomology (j) (openIntegralModel (j) (const)) d

/-- A choice of a geometric root gives cyclic trace coordinates on the
untwisted compact top group. -/
def affineLineConstantTrace (pos : 0 < m) (nz : (m : K) ≠ 0) : affineLineConstantGroup K m 2 ≃+ ZMod m :=
  ((affineLineCompactRestriction K (const) 0).trans
    (((Sheaf.functorH.{0} (P).smallEtaleTopology 2).mapIso
      (cyclicTateSheafIso (lineBase K) m pos nz)).addCommGroupIsoToAddEquiv)).trans
    (projectiveLineKummerTrace K m pos nz)

variable (k : Type) [Field k] [Fintype k]
local notation "C" => Alg k
local notation "P₀" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (Alg k))
local notation "Fr" => pencilLineConstantIso (geometricConstantFrobenius k)
local notation "Λ" => (constantSheaf (P₀).smallEtaleTopology Ab).obj (Z)
local notation "u" => isoRestrictionConstant (Fr) Ab (Z)
local notation "r" => isoRestriction (Fr) Ab
local notation "c" => isoRestrictionConstant (Fr) Ab (AddCommGrpCat.of (ULift.{0} ℤ))
local notation "q" => Fintype.card k

/-- The actual descent morphism for constant coefficients is the canonical
identification on the transformed étale neighbourhoods. -/
def affineLineConstantFrobenius (d : ℕ) :
    affineLineConstantGroup (Alg k) m d →+ affineLineConstantGroup (Alg k) m d :=
  compactCohomologyPullback (parameterLineChart (Alg k)) (Fr)
    (fun x ↦ (projectiveFieldMap_chart_mem (geometricConstantFrobenius k).toRingHom x).symm)
    (Λ) (asIso (u)).symm d

variable (pos : 0 < m) (nz : (m : Alg k) ≠ 0)

include pos nz in
theorem projectiveLineConstantFrobenius_eq (z : Sheaf.H.{0} (Λ) 2) :
    Sheaf.H.map (inv (u)) 2 (Sheaf.H.pullback (r) (c) (Λ) 2 z) = q • z := by
  let g := cyclicTateSheafIso (lineBase (Alg k)) m pos nz
  let F := etaleRoots (P₀) m
  let H := Sheaf.functorH.{0} (P₀).smallEtaleTopology 2
  let h := (asIso (u)) ≪≫ (r).mapIso g
  apply (H.mapIso h).addCommGroupIsoToAddEquiv.injective
  have pow : Sheaf.H.map (q • 𝟙 (Λ)) 2 z = q • z := by
    have eq := H.map_nsmul (f := 𝟙 (Λ)) (n:=q)
    rw [H.map_id] at eq
    exact ConcreteCategory.congr_hom eq z
  change Sheaf.H.map h.hom 2 (Sheaf.H.map (inv (u)) 2 _) = Sheaf.H.map h.hom 2 (q • z)
  rw [← pow,← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply]
  have first : inv (u) ≫ h.hom = (r).map g.hom := by simp [h]
  have last : (q • 𝟙 (Λ)) ≫ h.hom = g.hom := cyclicTateFrobenius_square m pos k nz
  rw [first,last,← Sheaf.H.pullback_naturality]
  apply (projectiveLineKummerTrace (Alg k) m pos nz).injective
  exact projectiveLineKummerTrace_pullback m pos (Alg k) nz (Fr) _

include pos nz in
/-- The Tate factor q on the untwisted compact free line, at every invertible
finite precision and on every actual compact class. -/
theorem affineLineConstantFrobenius_eq (z : affineLineConstantGroup (Alg k) m 2) :
    affineLineConstantFrobenius m k 2 z = q • z := by
  let e := affineLineCompactRestriction (Alg k) (Λ) 0
  apply e.injective
  change affineLineCompactRestriction (Alg k) (Λ) 0 _ = e (q • z)
  rw [affineLineCompactRestriction_apply,map_nsmul]
  have cmp := punctureInclusion_compactPullback (parameterLineChart (Alg k)) (Fr)
    (fun x ↦ (projectiveFieldMap_chart_mem (geometricConstantFrobenius k).toRingHom x).symm) (Λ) (asIso (u)).symm 2 z
  exact cmp.trans ((projectiveLineConstantFrobenius_eq m k pos nz _).trans
    (congrArg (q • ·) (affineLineCompactRestriction_apply (Alg k) (Λ) 0 z).symm))

end DimensionGrowth.EndpointOrthogonality
