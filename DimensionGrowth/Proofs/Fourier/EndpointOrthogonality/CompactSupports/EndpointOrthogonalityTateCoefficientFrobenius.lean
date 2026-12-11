/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricTateSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilConstantFieldAction
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAutomorphismCohomology
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts
import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Descent of the geometric cyclic trivialization of Kummer coefficients.
On literal sections the pullback of a chosen root of unity by geometric
Frobenius is its inverse Frobenius image. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine AffineEtaleStalk FixedSquareEllipticOpen
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
  (m : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0)

/-- Choice of a generator trivializes the group of roots over a geometric field. -/
def cyclicTateBasis : ZMod m ≃+ Additive (rootsOfUnity m K) := by
  letI : NeZero m := ⟨pos.ne'⟩
  letI : NeZero (m : K) := ⟨unit⟩
  let A := Additive (rootsOfUnity m K)
  have card : Nat.card A = m := HasEnoughRootsOfUnity.natCard_rootsOfUnity K m
  exact (ZMod.ringEquivCongr card.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv (G:=A) inferInstance)

local notation "J" => X.smallEtaleTopology
local notation "A" => AddCommGrpCat.of (ZMod m)
local notation "B" => AddCommGrpCat.of (Additive (rootsOfUnity m K))
local notation "t" => cyclicTateBasis m pos unit
local notation "g" => geometricRootsConstantIso f m pos unit

/-- The finite untwisted coefficient is compared to the full geometric Kummer sheaf. -/
def cyclicTateSheafIso : (constantSheaf (J) Ab).obj (A) ≅ etaleRoots X m :=
  (constantSheaf (J) Ab).mapIso (t).toAddCommGrpIso ≪≫ g

variable {T : Scheme.{0}}
abbrev constantTateLiteral (N : Ab) (V : T.Etaleᵒᵖ) :=
  (toSheafify T.smallEtaleTopology ((Functor.const T.Etaleᵒᵖ).obj N)).app V

private theorem literal_map {M N : Ab} (h : M ⟶ N) (V : T.Etaleᵒᵖ) (x : M) :
    (((constantSheaf T.smallEtaleTopology Ab).map h).hom.app V) (constantTateLiteral M V x) = constantTateLiteral N V (h x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality T.smallEtaleTopology ((Functor.const T.Etaleᵒᵖ).map h)) V) x).symm

/-- A literal residue class maps to the pullback of the corresponding root. -/
theorem cyclicTateSheafIso_section (V : X.Etaleᵒᵖ) (z : ZMod m) :
    (cyclicTateSheafIso f m pos unit).hom.hom.app V (constantTateLiteral (A) V z) =
      (constantRootsToEtale f m).app V ((t) z) := by
  let F := etaleRoots X m
  let η := constantRootsToEtale f m
  change (g).hom.hom.app V ((((constantSheaf (J) Ab).map (t).toAddCommGrpIso.hom).hom.app V) (constantTateLiteral (A) V z)) = _
  rw [literal_map]
  let w := (t) z
  have s := (toSheafify_naturality (J) η).symm
  have c := toSheafify_sheafifyLift (J) (𝟙 F.obj) F.property
  have eq : toSheafify (J) ((Functor.const X.Etaleᵒᵖ).obj (B)) ≫ (g).hom.hom = η := by
    change _ ≫ sheafifyMap (J) η ≫ ((sheafificationAdjunction (J) Ab).counit.app F).hom = _
    rw [← Category.assoc,s,Category.assoc,sheafificationAdjunction_counit_app_val,c,Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app eq V) w

private theorem literal_isoRestriction {Y : Scheme.{0}} (a : T ≅ Y) (N : Ab) (V : T.Etaleᵒᵖ) (z : N) :
    (isoRestrictionConstant a Ab N).hom.app V (constantTateLiteral N V z) = constantTateLiteral N ((openSite a.hom).op.obj V) z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_sheafifyLift T.smallEtaleTopology
    (Functor.whiskerLeft (openSite a.hom).op (toSheafify Y.smallEtaleTopology ((Functor.const _).obj N))) _) V) z

/-- Changing coefficients in the two homogeneous coordinates induces the same
change on the base of the projective line. -/
theorem projectiveFieldMap_base {L : Type} [Field L] (i : L →+* K) :
    projectiveFieldMap i ≫ lineBase L = lineBase K ≫ Spec.map (CommRingCat.ofHom i) := by
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
  have : IsIntegral P := lineIntegral K
  let j := parameterLineChart K
  let x := parameterClosedPoint K 0
  have inj : Function.Injective j.appTop := by
    intro b d h
    apply germ_injective_of_isIntegral P (j x) (show j x ∈ (⊤ : P.Opens) from trivial)
    apply (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv.injective
    change j.stalkMap x (P.presheaf.germ ⊤ (j x) trivial b) =
      j.stalkMap x (P.presheaf.germ ⊤ (j x) trivial d)
    rw [Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply]
    exact congrArg _ h
  have chart : j ≫ (projectiveFieldMap i ≫ lineBase L) = j ≫ (lineBase K ≫ Spec.map (CommRingCat.ofHom i)) := by
    change parameterLineChart K ≫ _ = parameterLineChart K ≫ _
    rw [← Category.assoc,projectiveFieldMap_chart,Category.assoc,chart_over,← Category.assoc,chart_over]
    unfold affineFieldMap
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.mapRingHom_comp_C i))
  apply (affineTarget _ _).injective
  apply RingHom.ext
  intro b
  apply inj
  have h := congrArg functionsOfMap chart
  rw [functionsOfMap_pre j,functionsOfMap_pre j] at h
  exact DFunLike.congr_fun h b

variable (k : Type) [Field k] [Fintype k]
local notation "C" => Alg k
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (Alg k))
local notation "Fr" => pencilLineConstantIso (geometricConstantFrobenius k)
local notation "q" => Fintype.card k
local notation "res" => isoRestriction (Fr) Ab
local notation "u" => isoRestrictionConstant (Fr) Ab (A)
variable (nz : (m : Alg k) ≠ 0)
local notation "gC" => cyclicTateSheafIso (lineBase (Alg k)) m pos nz

/-- The arithmetic factor on the actual comparison of constant and Kummer
sheaves is q. The equality holds before taking stalks or cohomology. -/
theorem cyclicTateFrobenius_square :
    (q • 𝟙 ((constantSheaf (P).smallEtaleTopology Ab).obj (A))) ≫ u ≫ (res).map (gC).hom =
      (gC).hom := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (P).smallEtaleTopology _ _ (etaleRoots (P) m).property
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.ext
  intro z
  let V' := (openSite (Fr).hom).op.obj V
  let c := cyclicTateBasis m pos nz
  let F := lineBase (Alg k)
  have scale : ((q • 𝟙 ((constantSheaf (P).smallEtaleTopology Ab).obj (A))).hom.app V)
      (constantTateLiteral (A) V z) = constantTateLiteral (A) V (q • z) := by
    change q • constantTateLiteral (A) V z = _
    exact (map_nsmul _ _ _).symm
  change (gC).hom.hom.app V' ((u).hom.app V (((q • 𝟙 ((constantSheaf (P).smallEtaleTopology Ab).obj (A))).hom.app V) (constantTateLiteral (A) V z))) = (gC).hom.hom.app V (constantTateLiteral (A) V z)
  rw [scale,literal_isoRestriction,cyclicTateSheafIso_section,cyclicTateSheafIso_section]
  apply rootsOfUnity.coe_injective
  let s := (geometricConstantFrobenius k).toRingHom
  have str : (V'.unop.hom ≫ F) = (V.unop.hom ≫ F) ≫ Spec.map (CommRingCat.ofHom s) := by
    change (V.unop.hom ≫ projectiveFieldMap s) ≫ F = _
    exact (Category.assoc ..).trans
      ((congrArg (V.unop.hom ≫ ·) (projectiveFieldMap_base s)).trans (Category.assoc ..).symm)
  change functionsOfMap (V'.unop.hom ≫ F) (c (q • z)).toMul.val.val =
    functionsOfMap (V.unop.hom ≫ F) (c z).toMul.val.val
  rw [str,functionsOfMap_spec,map_nsmul]
  apply congrArg (functionsOfMap (V.unop.hom ≫ F))
  change s ((c z).toMul.val.val ^ q) = (c z).toMul.val.val
  rw [map_pow]
  exact geometricConstantFrobenius_pow ((c z).toMul.val.val)

end DimensionGrowth.EndpointOrthogonality
