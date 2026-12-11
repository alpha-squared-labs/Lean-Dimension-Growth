/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKernelReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafRestrictScalarsNaturality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.MatrixContinuousModuleScalarSplitting
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ExtensionOfScalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LisseEtaleSheafMonodromy
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LissePermutationDirectImage

/-! Extension of scalars on a finite lisse character line over an arbitrary
map of finite commutative rings. The two rank-one representations represent
the same functor of compatible eigenvectors after restriction of scalars. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S] (ρ : R →+* S)
variable (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] (x : GeometricPoint X.obj)
local notation "G" => EtaleFundamentalGroup X.obj x
local notation "Rep" C:arg => FiniteTypeContinuousModule.{0,1,1} C (G)
local notation "res" => etaleModuleRestrictScalars ρ X.obj
local notation "repRes" P:arg => finiteTypeContinuousModuleRestrictScalars ρ P
local notation "L" C:arg => lisseEtaleSheaf B X x C
local notation "cmp" P:arg => lisseEtaleSheafRestrictScalarsModuleIso B X x ρ P
local notation "lin" h:arg => (h).hom.hom.hom.hom.hom

private def restrictRepHom {P Q : Rep S} (f : P ⟶ Q) : repRes P ⟶ repRes Q :=
  finiteTypeContinuousModuleLinearHom ((ModuleCat.restrictScalars.{1} ρ).map f.hom.hom.hom.hom).hom
    (fun g y ↦ ConcreteCategory.congr_hom (f.hom.hom.hom.comm g) y)

private theorem restrict_lisse_map {P Q : Rep S} (f : P ⟶ Q) :
    (res).map ((L S).map f) ≫ (cmp Q).hom = (cmp P).hom ≫ (L R).map (restrictRepHom ρ B X x f) :=
  lisseEtaleSheafRestrictScalarsIso_hom_naturality (B := B) (X := X) (x := x) (P₁ := P) (P₂ := Q)
    (P₁' := repRes P) (P₂' := repRes Q) ρ f (restrictRepHom ρ B X x f) (Iso.refl _) (fun _ ↦ rfl)
    (Iso.refl _) (fun _ ↦ rfl) rfl

variable (χ : EtaleFundamentalGroup X.obj x →* Rˣ) (τ : EtaleFundamentalGroup X.obj x →* Sˣ)
  (u : IsOpen (χ.ker : Set (EtaleFundamentalGroup X.obj x))) (v : IsOpen (τ.ker : Set (EtaleFundamentalGroup X.obj x)))
    (comp : ∀ g : EtaleFundamentalGroup X.obj x, ρ (χ g) = τ g)
local notation "M" => characterContinuousModule R χ u
local notation "N" => characterContinuousModule S τ v

private def characterScalarHom : (M) ⟶ repRes (N) := by
  let h : (M).obj.obj.obj.V →ₗ[R] (repRes (N)).obj.obj.obj.V :=
    { toFun := fun a ↦ ULift.up (ρ a.down)
      map_add' := fun a b ↦ ULift.ext (map_add ρ a.down b.down)
      map_smul' := fun a b ↦ ULift.ext (map_mul ρ a b.down) }
  exact finiteTypeContinuousModuleLinearHom h (fun g a ↦ ULift.ext (by
    change ρ ((χ g : R)*a.down) = (τ g : S)*ρ a.down
    rw [map_mul,comp]))


private theorem characterScalarHom_universal (T : Rep S) :
    Function.Bijective (fun f : (N) ⟶ T ↦ (characterScalarHom ρ B X x χ τ u v comp) ≫ restrictRepHom ρ B X x f) := by
  let oneR : (M).obj.obj.obj.V := ULift.up 1
  let oneS : (N).obj.obj.obj.V := ULift.up 1
  have mulF (f : (N) ⟶ T) (a : (N).obj.obj.obj.V) : (lin f) a = a.down • (lin f) oneS := by
    rw [← (lin f).map_smul]
    exact congrArg (lin f) (ULift.ext (mul_one a.down).symm)
  constructor
  · intro f g eq
    have h := congrArg (fun l : (M) ⟶ repRes T ↦ (lin l) oneR) eq
    change (lin f) (ULift.up (ρ 1)) = (lin g) (ULift.up (ρ 1)) at h
    rw [map_one] at h
    exact finiteTypeContinuousModule_hom_ext_apply (fun a ↦ (mulF f a).trans ((congrArg (a.down • ·) h).trans (mulF g a).symm))
  · intro e
    let y : T.obj.obj.obj.V := (lin e) oneR
    have scaled (a : R) : (lin e) (ULift.up a) = (ρ a) • y := by
      change (lin e) (ULift.up a) = a • (lin e) oneR
      rw [← (lin e).map_smul]
      exact congrArg (lin e) (ULift.ext (mul_one a).symm)
    have eigen (g : G) : (τ g : S) • y = (T.obj.obj.obj.ρ g).asHom.hom y := by
      have H := ConcreteCategory.congr_hom (e.hom.hom.hom.comm g) oneR
      change (lin e) (ULift.up ((χ g : R)*1)) = (T.obj.obj.obj.ρ g).asHom.hom y at H
      rwa [mul_one,scaled,comp] at H
    let f : (N) ⟶ T := finiteTypeContinuousModuleLinearHom
      { toFun := fun a ↦ a.down • y
        map_add' := fun a b ↦ add_smul _ _ _
        map_smul' := fun a b ↦ mul_smul _ _ _ }
      (fun g a ↦ by
        change ((τ g : S) * a.down) • y = (T.obj.obj.obj.ρ g).asHom.hom (a.down • y)
        rw [map_smul, mul_comm, mul_smul,eigen])
    exact ⟨f,finiteTypeContinuousModule_hom_ext_apply (fun a ↦ (scaled a.down).symm)⟩

private def characterLineUnit : (L R).obj (M) ⟶ (res).obj ((L S).obj (N)) :=
  (L R).map (characterScalarHom ρ B X x χ τ u v comp) ≫ (cmp (N)).inv

private theorem bijective_square {A₁ A₂ B₁ B₂ : Type*} {i : A₁ → A₂} {j : B₁ → B₂}
    {g : A₁ → B₁} {h : A₂ → B₂} (hi : Function.Bijective i) (hj : Function.Bijective j)
    (hg : Function.Bijective g) (w : ∀ a, h (i a) = j (g a)) : Function.Bijective h := by
  constructor
  · intro a b he
    obtain ⟨a,rfl⟩ := hi.surjective a
    obtain ⟨b,rfl⟩ := hi.surjective b
    exact congrArg i (hg.injective (hj.injective ((w a).symm.trans (he.trans (w b)))))
  · intro b
    obtain ⟨b,rfl⟩ := hj.surjective b
    obtain ⟨a,rfl⟩ := hg.surjective b
    exact ⟨i a,w a⟩

private theorem postIso_bijective {C : Type*} [Category* C] {U V W : C} (e : V ≅ W) :
    Function.Bijective (fun f : U ⟶ V ↦ f ≫ e.hom) :=
  ⟨fun _ _ h ↦ (cancel_mono e.hom).mp h, fun g ↦ ⟨g ≫ e.inv,by simp⟩⟩

private theorem characterLineUnit_fac {T : Rep S} (f : (N) ⟶ T) :
    characterLineUnit ρ B X x χ τ u v comp ≫ (res).map ((L S).map f) =
      (L R).map (characterScalarHom ρ B X x χ τ u v comp ≫ restrictRepHom ρ B X x f) ≫ (cmp T).inv := by
  rw [characterLineUnit,Functor.map_comp,Category.assoc,Category.assoc]
  apply congrArg ((L R).map (characterScalarHom ρ B X x χ τ u v comp) ≫ ·)
  rw [Iso.inv_comp_eq,← Category.assoc,← restrict_lisse_map,Category.assoc,Iso.hom_inv_id,Category.comp_id]

private theorem characterLineUnit_bijective (T : Rep S) :
    Function.Bijective (fun f : (L S).obj (N) ⟶ (L S).obj T ↦
      characterLineUnit ρ B X x χ τ u v comp ≫ (res).map f) :=
  bijective_square ((lisseEtaleSheafFullyFaithful B X x S).map_bijective (N) T)
    ((postIso_bijective (U := (L R).obj (M)) (cmp T).symm).comp
      ((lisseEtaleSheafFullyFaithful B X x R).map_bijective (M) (repRes T)))
    (characterScalarHom_universal ρ B X x χ τ u v comp T) (characterLineUnit_fac ρ B X x χ τ u v comp)

set_option maxHeartbeats 1600000 in
/-- The actual lisse realization of a rank-one character line commutes with
any homomorphism of finite coefficient rings carrying its character to the
new character, including ramified extensions and nonflat quotients. -/
def characterLineExtendScalars :
    (etaleModuleExtendScalars ρ X.obj).obj ((L R).obj (M)) ≅ (L S).obj (N) := by
  let A := (L R).obj (M)
  let C := (L S).obj (N)
  let j : A ⟶ (res).obj C := characterLineUnit ρ B X x χ τ u v comp
  let adj := etaleModuleExtendScalarsAdj ρ X.obj
  let P := (etaleModuleExtendScalars ρ X.obj).obj A
  let κ : P ⟶ C := (adj.homEquiv A C).symm j
  have bij (T : Rep S) : Function.Bijective (fun f : C ⟶ (L S).obj T ↦ κ ≫ f) := by
    have h := (adj.homEquiv A ((L S).obj T)).symm.bijective.comp (characterLineUnit_bijective ρ B X x χ τ u v comp T)
    convert h using 1
    funext f
    exact (adj.homEquiv_naturality_right_symm j f).symm
  have loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant S X.obj.smallEtaleTopology P :=
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_extendScalars X.obj.smallEtaleTopology R S ρ A
      (isFiniteTypeLocallyConstant_lisseEtaleSheaf B X x _)
  let D := finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite B X x S
  let T := D.functor.obj ⟨P,loc⟩
  let e : (L S).obj T ≅ P := (ObjectProperty.ι _).mapIso (D.unitIso.app ⟨P,loc⟩).symm
  let v' := ((bij T).surjective e.inv).choose
  have hv : κ ≫ v' = e.inv := ((bij T).surjective e.inv).choose_spec
  let v := v' ≫ e.hom
  have hv' : κ ≫ v = 𝟙 P := by rw [← Category.assoc,hv,Iso.inv_hom_id]
  exact ⟨κ,v,hv',(bij (N)).injective (by change κ ≫ v ≫ κ = κ ≫ 𝟙 C; rw [← Category.assoc,hv',Category.id_comp,Category.comp_id])⟩

end DimensionGrowth.Fourier
