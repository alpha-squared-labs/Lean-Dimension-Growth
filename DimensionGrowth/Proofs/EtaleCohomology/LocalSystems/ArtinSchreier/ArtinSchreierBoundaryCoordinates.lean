/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryFirst
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierCycleCoordinates
import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationScalarSections
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAutomorphismCohomology
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-! Global sections of the finite boundary quotient are its geometric germs.
Subtracting the germ at infinity gives coordinates on compact first cohomology
of the Artin–Schreier generator line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
namespace DimensionGrowth.EtaleCompactSections
set_option maxHeartbeats 650000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "M" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "loc" j:arg => compactConstantLocalization j M

def sectionTerminal (X : Scheme.{0}) : IsTerminal (baseObject X) :=
  IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)

/-- A sheaf supported on finitely many distinct closed geometric points has
all tuples of germs as its global sections. -/
def finitePunctureGlobalGerms {X : Scheme.{0}} {Ω I : Type} [Field Ω] [IsSepClosed Ω] [Finite I]
    (p : I → (Spec (.of Ω) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
    (F : Sheaf X.smallEtaleTopology Ab) (distinct : Function.Injective fun i ↦ p i default)
    (support : ∀ x : X, (∀ i, x ≠ p i default) → IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    Sheaf.H.{0} F 0 ≃+ ∀ i, ((Scheme.pointSmallEtale (p i)).sheafFiber (A := Ab)).obj F := by
  classical
  let := Fintype.ofFinite I
  let A (i : I) := (Scheme.pointSmallEtale (p i)).sheafFiber.obj F
  let D (i : I) := (Scheme.pointSmallEtale (p i)).skyscraperSheaf (A i)
  let H := Sheaf.functorH.{0} X.smallEtaleTopology 0
  have : PreservesLimit (Discrete.functor D) H := preservesProduct_of_preservesBiproduct H
  have := punctureGerms_isIso p F distinct support
  let E := (H.mapIso (asIso (punctureGerms p F)) ≪≫ PreservesProduct.iso H D).addCommGroupIsoToAddEquiv
  let B (i : I) := (Sheaf.H.equiv₀ (D i) (sectionTerminal X)).trans (skyscraperBaseSection p A i)
  let e := (E.toEquiv.trans (Concrete.productEquiv (fun i ↦ H.obj (D i)))).trans
    (Equiv.piCongrRight fun i ↦ (B i).toEquiv)
  let φ := AddMonoidHom.pi fun i ↦ globalEtaleGerm (p i) F
  refine AddEquiv.ofBijective φ ?_
  suffices eq : (φ : _ → _) = e from eq ▸ e.bijective
  funext z i
  change globalEtaleGerm (p i) F z = B i (Concrete.productEquiv (fun i ↦ H.obj (D i)) (E z) i)
  rw [Concrete.productEquiv_apply_apply]
  have comp : (H.mapIso (asIso (punctureGerms p F)) ≪≫ PreservesProduct.iso H D).hom ≫
      Pi.π (fun i ↦ H.obj (D i)) i = H.map ((Scheme.pointSmallEtale (p i)).skyscraperSheafAdjunction.unit.app F) := by
    simp only [Iso.trans_hom,Functor.mapIso_hom,asIso_hom,Category.assoc,PreservesProduct.iso_hom,
      piComparison_comp_π,← Functor.map_comp]
    exact congrArg H.map (Pi.lift_comp_π (fun j ↦ (Scheme.pointSmallEtale (p j)).skyscraperSheafAdjunction.unit.app F) i)
  rw [show Pi.π (fun i ↦ H.obj (D i)) i (E z) = _ from ConcreteCategory.congr_hom comp z]
  let b : (Scheme.pointSmallEtale (p i)).fiber.obj (baseObject X) := Over.homMk (p i) (Category.comp_id _)
  have hg := ((Scheme.pointSmallEtale (p i)).skyscraperPresheafHomEquiv_app_π
    («P» := F.obj) (𝟙 (A i)) (baseObject X) b).trans (Category.comp_id _)
  change _ = skyscraperBaseSection p A i (Sheaf.H.equiv₀ _ (sectionTerminal X) (Sheaf.H.map _ 0 z))
  rw [← Sheaf.H.equiv₀_naturality]
  exact (ConcreteCategory.congr_hom hg (Sheaf.H.equiv₀ F (sectionTerminal X) z)).symm

theorem boundaryMapStalkIso {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (outside : s default ∉ Set.range j) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (loc j).g) := by
  let Φ := Scheme.pointSmallEtale s
  apply ((compactConstantLocalization_shortExact j M).map_of_exact Φ.sheafFiber).isIso_g_iff.mpr
  let G := (extensionByZero j (ZMod 2)).obj (constantModTwoModule U)
  let J := forget₂ (ModuleCat.{0} (ZMod 2)) Ab
  have z := extensionByZero_geometricBoundary j (constantModTwoModule U) s outside
  exact (J.map_isZero z).of_iso ((Φ.sheafFiberCompIso J).app G)

/-- Identification at a complementary point via the actual quotient map. -/
def boundaryStalkScalar {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (outside : s default ∉ Set.range j) :
    ((Scheme.pointSmallEtale s).sheafFiber (A := Ab)).obj (loc j).X₃ ≃+ ZMod 2 := by
  let Φ := Scheme.pointSmallEtale s
  have := boundaryMapStalkIso j s outside
  exact ((asIso (Φ.sheafFiber.map (loc j).g)).symm ≪≫
    Φ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ZMod 2))).addCommGroupIsoToAddEquiv

theorem boundaryStalkScalar_map {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (outside : s default ∉ Set.range j)
    (z : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab)).obj (loc j).X₂) :
    boundaryStalkScalar j s outside ((Scheme.pointSmallEtale s).sheafFiber.map (loc j).g z) =
      ((Scheme.pointSmallEtale s).sheafFiberConstantSheafIso (AddCommGrpCat.of (ZMod 2))).hom z := by
  have := boundaryMapStalkIso j s outside
  let e := asIso ((Scheme.pointSmallEtale s).sheafFiber.map (loc j).g)
  exact congrArg ((Scheme.pointSmallEtale s).sheafFiberConstantSheafIso (AddCommGrpCat.of (ZMod 2))).hom
    (e.hom_inv_id_apply z)

/-- The literal constant cohomology class in degree zero. -/
def binaryGlobalConstant (X : Scheme.{0}) : ZMod 2 →+ Sheaf.H.{0} (constantModTwoAbelian X) 0 :=
  (Sheaf.H.equiv₀ _ (sectionTerminal X)).symm.toAddMonoidHom.comp
    ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod 2)))).app
      (op (baseObject X))).hom

theorem binaryGlobalConstant_surjective (X : Scheme.{0}) [IrreducibleSpace X] :
    Function.Surjective (binaryGlobalConstant X) := by
  let V := baseObject X
  let J := X.smallEtaleTopology
  let m := (toSheafify J ((Functor.const X.Etaleᵒᵖ).obj M)).app (op V)
  have : IrreducibleSpace V.left := inferInstanceAs (IrreducibleSpace X)
  have nonempty := (bot_not_cover_iff V).mpr (inferInstanceAs (Nonempty X))
  have me := Equiv.ofBijective m ⟨Presheaf.injective_app_of_isLocallyInjective_const J _ nonempty,
    constantSection_surjective_of_irreducible M V⟩
  let E := ((sheafToPresheaf J Ab ⋙ (evaluation _ _).obj (op V)).mapIso
    (constantUnderlyingAbelian (X:=X) M)).addCommGroupIsoToAddEquiv
  let e : ZMod 2 ≃ Sheaf.H.{0} (constantModTwoAbelian X) 0 := (me.trans E.toEquiv).trans (Sheaf.H.equiv₀ (constantModTwoAbelian X) (sectionTerminal X)).symm.toEquiv
  apply (Finite.injective_iff_surjective_of_equiv e).mp
  exact (Sheaf.H.equiv₀ _ (sectionTerminal X)).symm.injective.comp
    (Presheaf.injective_app_of_isLocallyInjective_const J _ nonempty)

theorem binaryGlobalConstant_germ {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (v : ZMod 2) :
    ((Scheme.pointSmallEtale s).sheafFiberConstantSheafIso (AddCommGrpCat.of (ZMod 2))).hom
      (globalEtaleGerm s (constantModTwoAbelian X) (binaryGlobalConstant X v)) = v := by
  let V := baseObject X
  let b : (Scheme.pointSmallEtale s).fiber.obj V := Over.homMk s (Category.comp_id _)
  let η := toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod 2)))
  let e := Sheaf.H.equiv₀ (constantModTwoAbelian X) (sectionTerminal X)
  change ((Scheme.pointSmallEtale s).sheafFiberConstantSheafIso (AddCommGrpCat.of (ZMod 2))).hom
    ((Scheme.pointSmallEtale s).toPresheafFiber V b (constantModTwoAbelian X).obj (e (e.symm (η.app _ v)))) = v
  rw [AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom ((Scheme.pointSmallEtale s).toSheafify_toPresheafFiber_sheafFiberConstantSheafIso_hom
    (AddCommGrpCat.of (ZMod 2)) V b) v

/-- Germ coordinates of the finite-boundary quotient, using any identification
of its underlying points with a finite parameter set. -/
def compactBoundaryCoordinates {X U : Scheme.{0}} {Ω I : Type} [Field Ω] [IsAlgClosed Ω] [Finite I]
    (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType f]
    (idx : I ≃ {x : X // x ∉ Set.range j}) :
    Sheaf.H.{0} (loc j).X₃ 0 ≃+ (I → ZMod 2) := by
  let Z : Set X := (Set.range j)ᶜ
  have closed : IsClosed Z := j.isOpenEmbedding.isOpen_range.isClosed_compl
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  have : Finite Z := Finite.of_equiv _ idx
  have pc (x : Z) : IsClosed {(x : X)} := by
    simpa only [Set.image_singleton] using closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := x))
  let p (i : I) := pointOfClosedPoint f (idx i).val (pc (idx i))
  let (i : I) : IsClosedImmersion (p i) := isClosedImmersion_of_comp_eq_id f _ (pointOfClosedPoint_comp ..)
  have image (i : I) : p i default = (idx i).val := pointOfClosedPoint_apply ..
  have distinct : Function.Injective fun i ↦ p i default := fun i l h ↦
    idx.injective (Subtype.ext (((image i).symm.trans h).trans (image l)))
  have support (x : X) (h : ∀ i : I, x ≠ p i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (loc j).X₃) := by
    apply compactConstantLocalization_zero_on_open
    rw [geometricPoint_image]
    by_contra hx
    obtain ⟨i,hi⟩ := idx.surjective ⟨x,hx⟩
    exact h i (((image i).trans (congrArg Subtype.val hi)).symm)
  exact (finitePunctureGlobalGerms p _ distinct support).trans
    (AddEquiv.piCongrRight fun i ↦ boundaryStalkScalar j (p i) ((image i).symm ▸ (idx i).property))

/-- Restricting a global binary constant gives that same value at each puncture. -/
theorem compactBoundaryCoordinates_constant {X U : Scheme.{0}} {Ω I : Type} [Field Ω] [IsAlgClosed Ω] [Finite I]
    (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType f]
    (idx : I ≃ {x : X // x ∉ Set.range j}) (v : ZMod 2) (i : I) :
    compactBoundaryCoordinates j f idx (Sheaf.H.map (loc j).g 0 (binaryGlobalConstant X v)) i = v := by
  unfold compactBoundaryCoordinates
  change (boundaryStalkScalar j _ (by simpa only [pointOfClosedPoint_apply] using (idx i).property))
    (globalEtaleGerm _ _ (Sheaf.H.map (loc j).g 0 (binaryGlobalConstant X v))) = v
  rw [globalEtaleGerm_natural,boundaryStalkScalar_map]
  exact binaryGlobalConstant_germ _ v

namespace ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)]
local notation "X₀" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local instance : IsIntegral X₀ := lineIntegral K
local instance (priority := 3000) : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType

/-- Normalize the function of boundary germs by subtracting its value at the
marked puncture from each of the other values. -/
def normalizedBoundaryGerms {U : Scheme.{0}} {I : Type} [Finite I] (j : U ⟶ X₀) [IsOpenImmersion j]
    (idx : Option I ≃ {x : X₀ // x ∉ Set.range j}) : Sheaf.H.{0} (loc j).X₃ 0 →+ (I → ZMod 2) :=
  let e := compactBoundaryCoordinates j (lineBase K) idx
  (AddMonoidHom.pi fun i ↦ Pi.evalAddMonoidHom (fun _ : Option I ↦ ZMod 2) (some i) -
    Pi.evalAddMonoidHom (fun _ : Option I ↦ ZMod 2) none).comp e.toAddMonoidHom

omit [NeZero (2:K)] in
theorem normalizedBoundaryGerms_surjective {U : Scheme.{0}} {I : Type} [Finite I] (j : U ⟶ X₀) [IsOpenImmersion j]
    (idx : Option I ≃ {x : X₀ // x ∉ Set.range j}) : Function.Surjective (normalizedBoundaryGerms K j idx) := by
  let e := compactBoundaryCoordinates j (lineBase K) idx
  intro g
  let h (i : Option I) := i.elim (0 : ZMod 2) g
  refine ⟨e.symm h,funext fun i ↦ ?_⟩
  change e (e.symm h) (some i) - e (e.symm h) none = g i
  rw [e.apply_symm_apply]
  exact sub_zero _

omit [NeZero (2:K)] in
theorem normalizedBoundaryGerms_ker {U : Scheme.{0}} {I : Type} [Finite I] (j : U ⟶ X₀) [IsOpenImmersion j]
    (idx : Option I ≃ {x : X₀ // x ∉ Set.range j}) :
    (normalizedBoundaryGerms K j idx).ker = (Sheaf.H.map (loc j).g 0).range := by
  let e := compactBoundaryCoordinates j (lineBase K) idx
  ext s
  constructor
  · intro hs
    have h : normalizedBoundaryGerms K j idx s = 0 := hs
    refine ⟨binaryGlobalConstant _ (e s none),e.injective (funext fun i ↦ ?_)⟩
    rw [show e (Sheaf.H.map (loc j).g 0 (binaryGlobalConstant _ (e s none))) i = e s none from
      compactBoundaryCoordinates_constant ..]
    cases i with
    | none => rfl
    | some i => exact (sub_eq_zero.mp (congrFun h i)).symm
  · rintro ⟨s,rfl⟩
    obtain ⟨v,rfl⟩ := binaryGlobalConstant_surjective _ s
    apply _root_.funext
    intro i
    change e _ (some i) - e _ none = 0
    rw [show e (Sheaf.H.map (loc j).g 0 (binaryGlobalConstant _ v)) (some i) = v from
      compactBoundaryCoordinates_constant ..,show e (Sheaf.H.map (loc j).g 0 (binaryGlobalConstant _ v)) none = v from
      compactBoundaryCoordinates_constant ..,sub_self]

/-- Compact binary first cohomology of a projective line with a marked
boundary point, written in its other boundary coordinates. -/
def projectiveLine_compactFirst_coordinates {U : Scheme.{0}} {I : Type} [Finite I]
    (j : U ⟶ X₀) [IsOpenImmersion j] (idx : Option I ≃ {x : X₀ // x ∉ Set.range j}) :
    compactCohomology j (constantModTwoModule U) 1 ≃+ (I → ZMod 2) :=
  (projectiveLine_compactModTwoFirst_boundaryQuotient K j).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (normalizedBoundaryGerms_ker K j idx).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (normalizedBoundaryGerms_surjective K j idx)))

/-- On the actual connecting class the coordinates are the differences of
its boundary germs with the marked one. -/
theorem projectiveLine_compactFirst_coordinates_δ {U : Scheme.{0}} {I : Type} [Finite I]
    (j : U ⟶ X₀) [IsOpenImmersion j] (idx : Option I ≃ {x : X₀ // x ∉ Set.range j})
    (z : Sheaf.H.{0} (loc j).X₃ 0) :
    projectiveLine_compactFirst_coordinates K j idx
      (Sheaf.H.δ (compactConstantLocalization_shortExact j M) 0 1 rfl z) = normalizedBoundaryGerms K j idx z := by
  let E := projectiveLine_compactModTwoFirst_boundaryQuotient K j
  let c : Sheaf.H.{0} (loc j).X₃ 0 ⧸ (Sheaf.H.map (loc j).g 0).range := QuotientAddGroup.mk z
  have boundary : E c = Sheaf.H.δ (compactConstantLocalization_shortExact j M) 0 1 rfl z := rfl
  rw [← boundary]
  unfold projectiveLine_compactFirst_coordinates
  rw [AddEquiv.trans_apply]
  rw [E.symm_apply_apply]
  rfl

/-- For an automorphism lifting to the localization sequence, equivariance on
compact first cohomology follows by testing its degree-zero map on boundary
germs, including the fixed marked puncture. -/
theorem projectiveLine_compactFirst_equivariant_of_germs {U : Scheme.{0}} {I : Type} [Finite I]
    (j : U ⟶ X₀) [IsOpenImmersion j] (idx : Option I ≃ {x : X₀ // x ∉ Set.range j})
    (a : X₀ ≅ X₀) (τ : Equiv.Perm I)
    (φ : (loc j).map (isoRestriction a Ab) ⟶ loc j)
    (germs : ∀ (z : Sheaf.H.{0} (loc j).X₃ 0) (r : Option I),
      compactBoundaryCoordinates j (lineBase K) idx (Sheaf.H.map φ.τ₃ 0
        (Sheaf.H.pullback (isoRestriction a Ab) (isoRestrictionConstant a Ab (AddCommGrpCat.of (ULift.{0} ℤ))) _ 0 z)) r =
      compactBoundaryCoordinates j (lineBase K) idx z (τ.optionCongr r))
    (x : compactCohomology j (constantModTwoModule U) 1) (i : I) :
    projectiveLine_compactFirst_coordinates K j idx (Sheaf.H.map φ.τ₁ 1
      (Sheaf.H.pullback (isoRestriction a Ab) (isoRestrictionConstant a Ab (AddCommGrpCat.of (ULift.{0} ℤ))) _ 1 x)) i =
      projectiveLine_compactFirst_coordinates K j idx x (τ i) := by
  let h := compactConstantLocalization_shortExact j M
  have zero : Subsingleton (Sheaf.H.{0} (loc j).X₂ 1) := projectiveLine_modTwoFirst_zero K
  obtain ⟨z,rfl⟩ := Sheaf.H.longSequence_exact₁ h x (zero.elim _ 0) rfl
  rw [Sheaf.H.map_pullback_δ (isoRestriction a Ab) _ h h φ,projectiveLine_compactFirst_coordinates_δ,
    projectiveLine_compactFirst_coordinates_δ]
  exact congrArg₂ (· - ·) (germs z (some i)) (germs z none)

/-- Coordinates on the original Artin–Schreier covering group. The marked
puncture is infinity, and each distinct base root contributes one full fibre. -/
def generatorCompactFirst_coordinates (k : Type) [Field k] [Fintype k] [Algebra k K]
    (D : K[X]) (nz : D ≠ 0) :
    compactCohomology (generatorCompactOpen K k D) (constantModTwoModule _) 1 ≃+
      (({b : K // b ∈ D.roots} × k) → ZMod 2) := by
  classical
  exact projectiveLine_compactFirst_coordinates K _ (generatorCompactOpen_boundaryEquiv K k D nz)

end ParameterProjectiveLine
end DimensionGrowth.EtaleCompactSections
