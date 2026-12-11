/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterVectorClasses
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularLineClasses
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherDirectImageCoefficients
public import TauCeti.CategoryTheory.Sites.Linear
public import StacksFrontier.Homology.DerivedLinear
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherDirectImageCoefficients

/-! The top classes of the constant relative projective line with its full
regular coefficient action. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleBaseChange.DerivedComparison
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "D" => forget₂ M Ab
local notation "J" Z:arg => Scheme.smallEtaleTopology Z
local notation "U" Z:arg => sheafCompose (J Z) (D)
local notation "CM" Z:arg => constantSheaf (J Z) M
local notation "CA" Z:arg => constantSheaf (J Z) Ab

private def linearLift {S : Scheme.{0}} {F G : Sheaf (J S) M} (u : (U S).obj F ⟶ (U S).obj G)
    (h : ∀ r : Λ, (U S).map (r • 𝟙 F) ≫ u = u ≫ (U S).map (r • 𝟙 G)) : F ⟶ G := by
  have eq (r : Λ) (V : S.Etaleᵒᵖ) := congrArg
    (fun f : (U S).obj F ⟶ (U S).obj G ↦ f.hom.app V) (h r)
  let m (V : S.Etaleᵒᵖ) : F.obj.obj V →ₗ[Λ] G.obj.obj V :=
    { (u.hom.app V).hom with
      map_smul' := fun r x ↦ DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (eq r V)) x }
  exact ⟨{app := fun V ↦ ModuleCat.ofHom (m V)
          naturality := fun _ _ i ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ u.hom.naturality_apply i x)}⟩

private def linearLiftIso {S : Scheme.{0}} {F G : Sheaf (J S) M} (e : (U S).obj F ≅ (U S).obj G)
    (h : ∀ r : Λ, (U S).map (r • 𝟙 F) ≫ e.hom = e.hom ≫ (U S).map (r • 𝟙 G)) : F ≅ G := by
  let v := linearLift e.hom h
  have eq : (U S).map v = e.hom := by ext V x; rfl
  have : IsIso ((U S).map v) := by rw [eq]; infer_instance
  have := isIso_of_reflects_iso v (U S)
  exact asIso v

private def constantForget (S : Scheme.{0}) : (CM S) ⋙ (U S) ≅ (D) ⋙ (CA S) := by
  letI : (D).IsLeftAdjoint := inferInstanceAs
    ((ModuleCat.restrictScalars.{0} (Int.castRingHom Λ) ⋙ forget₂ (ModuleCat.{0} ℤ) Ab).IsLeftAdjoint)
  exact constantCommuteCompose _ _

attribute [local instance] EtaleBaseChange.forgetLimits EtaleBaseChange.forgetColimits EtaleBaseChange.forgetAdditive

private def derivedConstantForget {X S : Scheme.{0}} (p : X ⟶ S) (d : ℕ) :
    ((CM X) ⋙ (push p Λ).rightDerived d) ⋙ (U S) ≅
      (D) ⋙ (CA X) ⋙ (abelianEtalePush p).rightDerived d := by
  let c := deriveSquare (T := push p Λ) (B := abelianEtalePush p) («U» := U X) (V := U S) (𝟙 _) d
  have : IsIso c := higherForget_isIso p d
  exact Functor.isoWhiskerLeft (CM X) (asIso c) ≪≫
    Functor.isoWhiskerRight (constantForget X) ((abelianEtalePush p).rightDerived d)

private instance constLinear (S : Scheme.{0}) : Functor.Linear Λ (CM S) := by
  let : Functor.Linear Λ (Functor.const S.Etaleᵒᵖ : M ⥤ _) := ⟨fun _ _ ↦ rfl⟩
  exact inferInstanceAs (Functor.Linear Λ (Functor.const _ ⋙ presheafToSheaf (J S) M))

private instance pushLinear {X S : Scheme.{0}} (p : X ⟶ S) : Functor.Linear Λ (push p Λ) :=
  ⟨fun _ _ ↦ rfl⟩

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] {S : Scheme.{0}}
  (g : S ⟶ Spec (.of K)) [LocallyOfFiniteType g]
local notation "T" => standardLineProjectiveCompactification K
local notation "P" => pullback (T).p g
local notation "q" => pullback.snd (T).p g

/-- The constant binary coefficient algebra generates the top direct image
as a module over itself on every locally finite type parameter. -/
@[no_expose] def projectiveParameterBinaryModuleIso (a : ℕ) (R : Type) [CommRing R]
    [Algebra (ZMod (2^a)) R] [Finite R] :
    (constantSheaf (J S) (ModuleCat.{0} R)).obj (ModuleCat.of R R) ≅
      ((constantSheaf (J (P)) _) ⋙ (push (q) R).rightDerived 2).obj (ModuleCat.of R R) := by
  let N := ModuleCat.of R R
  let H := (push (q) R).rightDerived 2
  have : Functor.Linear R H := Stacks.DerivedLinear.rightDerived_linear (R := R) _ 2
  let F := constantSheaf (J S) (ModuleCat.{0} R)
  let G := constantSheaf (J (P)) (ModuleCat.{0} R) ⋙ H
  let A := @constantForget R _ S
  let B := @derivedConstantForget R _ _ _ (q) 2
  let c := projectiveLineParameterVectorIso K g a R
  let e := A.app N ≪≫ c ≪≫ (B.app N).symm
  apply linearLiftIso e
  intro r
  let h : N ⟶ N := r • 𝟙 N
  let u := Algebra.lmul (ZMod (2^a)) R r
  let D₀ := forget₂ (ModuleCat.{0} R) Ab
  let U₀ := sheafCompose (J S) D₀
  let F₀ := D₀ ⋙ (CA S)
  let G₀ := D₀ ⋙ (CA (P)) ⋙ (abelianEtalePush (q)).rightDerived 2
  have eq : D₀.map h = AddCommGrpCat.ofHom u.toAddMonoidHom := by ext x; rfl
  have s₁ : CommSq (U₀.map (F.map h)) (A.hom.app N) (A.hom.app N) (F₀.map h) :=
    ⟨A.hom.naturality h⟩
  have s₂ : CommSq (F₀.map h) c.hom c.hom (G₀.map h) := by
    constructor
    change (CA S).map (D₀.map h) ≫ c.hom = c.hom ≫ ((CA (P)) ⋙ _).map (D₀.map h)
    rw [eq]
    exact projectiveLineParameterVectorIso_linear K g a u
  have s₃ : CommSq (G₀.map h) (B.inv.app N) (B.inv.app N) (U₀.map (G.map h)) :=
    ⟨B.inv.naturality h⟩
  have left : F.map h = r • 𝟙 (F.obj N) := by dsimp only [h]; rw [Functor.map_smul,CategoryTheory.Functor.map_id]
  have right : G.map h = r • 𝟙 (G.obj N) := by dsimp only [h]; rw [Functor.map_smul,CategoryTheory.Functor.map_id]
  rw [← left, ← right]
  exact (s₁.vert_comp (s₂.vert_comp s₃)).w

/-- Over the whole locally finite type parameter the genuine module-valued
top direct image with the regular binary coefficient ring is a free
constant line over that ring. -/
@[no_expose] def projectiveParameterRegularModuleIso (k : Type) [Field k] [Fintype k] (a : ℕ) :
    (constantSheaf (J S) (ModuleCat.{0} (Level k a))).obj (ModuleCat.of (Level k a) (Level k a)) ≅
      (((constantSheaf (J (P)) _) ⋙ (push (q) (Level k a)).rightDerived 2)).obj
        (ModuleCat.of (Level k a) (Level k a)) := by
  have := finite_level k a
  exact projectiveParameterBinaryModuleIso K g a (Level k a)

end DimensionGrowth.EndpointOrthogonality
