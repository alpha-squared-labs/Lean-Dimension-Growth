/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCoefficientMap
import all DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCoefficientMap
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantDeckCoefficients
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierFixedBoundaryEigenspaces
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierFixedBoundaryEigenspaces
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorShapiroDeck

/-! Finite free extension of the true compact étale groups of an open
immersion, equivariant for geometric automorphisms extending across the boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Fourier
open EtaleCompactSections Deligne EtaleLinearHom
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (d : ℕ)
    {R S I : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype I] (basis : Module.Basis I R S)
local notation "ρ" => algebraMap R S
local notation "G" C:arg => constantCompactModules j d C
local notation "C" B:arg => constantSheaf U.smallEtaleTopology (ModuleCat.{0} B)
local notation "res" => ModuleCat.restrictScalars.{0} (ρ)
local notation "E" => ModuleCat.extendScalars.{0,0,0} (ρ)
local notation "adj" => ModuleCat.extendRestrictScalarsAdj.{0,0,0} (ρ)
local notation "u" N:arg => (adj).unit.app N

/-- The linear extension of the plain coefficient unit at a fixed input module. -/
def tensorConstantCompact (M : ModuleCat.{0} R) :
    (E).obj ((G R).obj M) ⟶ (G S).obj ((E).obj M) :=
  ((adj).homEquiv _ _).symm (compactConstantMap j d (ρ) (u M))

theorem tensorConstantCompact_one (M : ModuleCat.{0} R) (x : (G R).obj M) :
    tensorConstantCompact j d (S:=S) M ((1:S) ⊗ₜ[R,ρ] x) = compactConstantMap j d (ρ) (u M) x := by
  let t := tensorConstantCompact j d (S:=S) M
  have h : (adj).homEquiv _ _ t = _ := (Equiv.apply_symm_apply _ (compactConstantMap j d (ρ) (u M)))
  exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply t x).symm.trans (ConcreteCategory.congr_hom h x)

include basis in
theorem tensorConstantCompact_isIso (M : ModuleCat.{0} R) : IsIso (tensorConstantCompact j d (S:=S) M) := by
  let : (C R).Additive := inferInstance
  let : (G R).Additive := inferInstanceAs ((C R) ⋙ fourierCompactModuleFunctor j R d).Additive
  let : (C S).Linear S := constantModuleSheaf_linear S
  let : (fourierCompactModuleFunctor j S d).Linear S := compactModuleFunctor_linear j S d
  let : (G S).Linear S := inferInstanceAs (CategoryTheory.Functor.Linear S ((C S) ⋙ fourierCompactModuleFunctor j S d))
  let N := (E).obj M
  let e := readConstantCompact j d (ρ) N
  let t := tensorConstantCompact j d (S:=S) M
  apply finiteExtension_isIso_of_columns basis (G R) M e t
  intro i x
  let m := basis i • 𝟙 N
  have scaled : t (basis i ⊗ₜ[R,ρ] x) = (G S).map m (compactConstantMap j d (ρ) (u M) x) := by
    dsimp only [m]
    rw [Functor.map_smul,CategoryTheory.Functor.map_id,← tensorConstantCompact_one]
    change _ = basis i • t.hom ((1:S) ⊗ₜ[R,ρ] x)
    rw [← LinearMap.map_smul,ModuleCat.ExtendScalars.smul_tmul,mul_one]
  have post := ConcreteCategory.congr_hom (compactConstantMap_post j d (ρ) (u M) m) x
  change e.hom (t (basis i ⊗ₜ[R,ρ] x)) = (G R).map ((u M) ≫ (res).map m) x
  rw [scaled]
  refine (congrArg e.hom post.symm).trans ?_
  exact ConcreteCategory.congr_hom (compactConstantMap_read j d (ρ) ((u M) ≫ (res).map m)) x

local notation "oneR" => ModuleCat.of R R
local notation "oneS" => ModuleCat.of S S
/-- Scalar extension takes the original unit to the new coefficient unit. -/
def compactScalarUnit : (E).obj (oneR) ≅ (oneS) :=
  ((extendScalarsTensor R S (oneR)).trans (TensorProduct.AlgebraTensorModule.rid R S S)).toModuleIso
local notation "eps" => (compactScalarUnit (R:=R) (S:=S)).hom
local notation "inc" => (u (oneR)) ≫ (res).map (eps)
include basis in
/-- All degrees, all open immersions, and the original compact cohomology
over the two coefficient rings. -/
def curveScalarEquiv : (S ⊗[R] (G R).obj (oneR)) ≃ₗ[S] (G S).obj (oneS) := by
  have := tensorConstantCompact_isIso j d basis (oneR)
  exact (extendScalarsTensor R S ((G R).obj (oneR))).symm.trans
    (((asIso (tensorConstantCompact j d (S:=S) (oneR))) ≪≫ (G S).mapIso (compactScalarUnit (R:=R) (S:=S))).toLinearEquiv)

theorem curveScalarEquiv_one (x : (G R).obj (oneR)) :
    curveScalarEquiv j d basis ((1:S) ⊗ₜ[R] x) = compactConstantMap j d (ρ) (inc) x := by
  have id := (extendScalarsTensor R S ((G R).obj (oneR))).symm_apply_apply ((1:S) ⊗ₜ[R,ρ] x)
  change (G S).map (eps) (tensorConstantCompact j d (S:=S) (oneR) ((extendScalarsTensor R S _).symm ((1:S) ⊗ₜ[R] x))) = _
  rw [← extendScalarsTensor_tmul,id]
  rw [tensorConstantCompact_one]
  exact (ConcreteCategory.congr_hom (compactConstantMap_post j d (ρ) (u (oneR)) (eps)) x).symm

variable (a : U ≅ U) (b : X ≅ X) (hi : a.hom ≫ j = j ≫ b.hom)
local notation "A" B:arg => isoRestriction a (ModuleCat.{0} B)
local notation "rU" => EtaleLinearHom.restrictCoeff U (ρ)
local notation "D" B:arg => compactDeckAction j a b hi (inv (isoRestrictionConstant a (ModuleCat.{0} B) (ModuleCat.of B B))) d

/-- The scalar comparison sends tensor-extended geometric deck pullback to
that same geometric pullback over the larger ring. -/
theorem curveScalarEquiv_deck (x : S ⊗[R] (G R).obj (oneR)) :
    curveScalarEquiv j d basis ((D R).baseChange S x) = (D S) (curveScalarEquiv j d basis x) := by
  let c := (constantCommuteCompose U.smallEtaleTopology (res)).app (oneS)
  let v := constantSemiMap (U:=U) (ρ) (inc)
  let p := asIso (isoRestrictionConstant a (ModuleCat.{0} R) (oneR))
  let q := asIso (isoRestrictionConstant a (ModuleCat.{0} S) (oneS))
  have left := constantDeck_natural (U:=U) a (inc)
  have right := constantDeck_restrict (U:=U) a (ρ) (oneS)
  have sq : p.inv ≫ v = (A R).map v ≫ (rU).map q.inv := by
    apply (cancel_epi p.hom).mp
    apply (cancel_mono ((rU).mapIso q).hom).mp
    change (p.hom ≫ p.inv ≫ v) ≫ (rU).map q.hom =
      (p.hom ≫ (A R).map v ≫ (rU).map q.inv) ≫ (rU).map q.hom
    simp only [Category.assoc,Iso.hom_inv_id_assoc,← Functor.map_comp,q.inv_hom_id,CategoryTheory.Functor.map_id]
    change ((C R).map (inc) ≫ c.inv) ≫ _ = _ ≫ (A R).map ((C R).map (inc) ≫ c.inv)
    have step : c.inv ≫ (rU).map q.hom = _ := right
    rw [Category.assoc,step,(A R).map_comp ((C R).map (inc)) c.inv,← Category.assoc]
    exact congrArg (· ≫ (A R).map c.inv) left |>.trans (Category.assoc _ _ _)
  have one (y : (G R).obj (oneR)) :
      compactConstantMap j d (ρ) (inc) ((D R) y) = (D S) (compactConstantMap j d (ρ) (inc) y) :=
    compactDeckAction_semilinear j a b hi (ρ) v p.inv q.inv sq d y
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s y =>
    have h : s ⊗ₜ[R] y = s • ((1:S) ⊗ₜ[R] y) := by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,LinearMap.map_smul,LinearEquiv.map_smul,LinearEquiv.map_smul,LinearMap.map_smul]
    apply congrArg (s • ·)
    rw [LinearMap.baseChange_tmul,curveScalarEquiv_one,curveScalarEquiv_one,one]

local notation "F₂" => ZMod 2
local notation "v₂" => inv (isoRestrictionConstant a (ModuleCat.{0} (F₂)) (ModuleCat.of (F₂) (F₂)))

theorem compactDeckAction_binary (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j) :
    compactDeckAction j a b hi (v₂) 1 = compactBinaryDeckEnd j b pres := by
  let M := ModuleCat.of (F₂) (F₂)
  let F := constantModTwoModule U
  let c := asIso (isoRestrictionConstant a (ModuleCat.{0} (F₂)) M)
  let e := (openDeckExtensionIso a b hi F).symm ≪≫ (extensionByZero j (F₂)).mapIso c.symm
  let forget := sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} (F₂)) AddCommGrpCat.{0})
  have sq := compactBinaryDeckIso_hom j b pres (forget.mapIso e)
  ext1 x
  let y := Sheaf.H.pullback.{0,0,0,0,1,0,1} (isoRestriction b AddCommGrpCat.{0})
    (isoRestrictionConstant b AddCommGrpCat.{0} (AddCommGrpCat.of (ULift.{0} ℤ))) (compactAbelianSheaf j F) 1 x
  exact congrArg (fun w ↦ Sheaf.H.map.{0,0,0,1} w 1 y) sq

/-- For the exact binary pullback used in the localization sequence, extension
to any finite binary field intertwines the genuine finite-coefficient pullback. -/
theorem binaryCurveScalarEquiv_deck (T : Type) [Field T] [Finite T] [CharP T 2] [Algebra (F₂) T]
    (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j) (x : T ⊗[F₂] binaryCompactFirst j) :
    curveScalarEquiv j 1 (Module.finBasis (F₂) T) ((compactBinaryDeckEnd j b pres).baseChange T x) =
      compactDeckAction j a b hi (inv (isoRestrictionConstant a (ModuleCat.{0} T) (ModuleCat.of T T))) 1
        (curveScalarEquiv j 1 (Module.finBasis (F₂) T) x) := by
  rw [← compactDeckAction_binary j a b hi pres]
  exact curveScalarEquiv_deck j 1 (Module.finBasis (F₂) T) a b hi x

end DimensionGrowth.Fourier
