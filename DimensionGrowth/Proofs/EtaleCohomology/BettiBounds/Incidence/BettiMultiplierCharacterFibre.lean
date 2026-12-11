/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSchemeMonodromy
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafCoefficientStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierLevelSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafStalkLinear

/-! Evaluation on the common finite étale torsor compares the project's
character stalk with the character module used in multiplier elimination. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {L A Ω : Type} [Field L] [Fintype L] [CommRing A] [Algebra L A]
    [ConnectedSpace (Spec (.of A))] [Field Ω] [IsAlgClosed Ω] [Algebra L Ω]
    (r : A) (et : Algebra.Etale A (Cover L r)) (f : A →+* Ω)
    (base : ∀ a : L, f (algebraMap L A a) = algebraMap L Ω a)
local notation "pt" => basePoint f
local notation "torsor" => Stacks.ArtinSchreier.torsorCover L A r
local notation "P" => (finiteEtaleFiberFunctor (pt)).obj (Stacks.ArtinSchreier.cover L A r)
local notation "roots" => (siteLiftsEquiv (k := L) f r et).trans (rootAtPoint r et f)

include base in
private theorem multiplierFibre_root_smul (p z : P) (σ : EtaleFundamentalGroup _ (pt)) :
    (roots) (σ • z) = shift ((roots) z) (((torsor).character (pt) p σ).toAdd) := by
  rw [(torsor).smul_eq_character (pt) p σ z]
  change rootAtPoint r et f (siteLiftsEquiv f r et ((finiteEtaleFiberFunctor (pt)).map
    (Stacks.ArtinSchreier.coverTranslate L A r _) z)) = _
  rw [siteLiftsEquiv_deck]
  exact geometricPointsEquiv_deck L r et f base _ _

variable {R : Type} [CommRing R] (χ : AddChar L R)
local notation "stalk" χ:arg => ((sitePointOf f).sheafFiber (A := ModuleCat.{0} R)).obj (ArtinSchreierTwist.characterSheaf r et χ)
local notation "value" χ:arg z:arg => characterStalkEvaluation r et χ f base ((roots) z)
local notation "scalarChar" χ:arg p:arg => Stacks.ArtinSchreier.artinSchreierCharacter L A r χ (pt) p

/-- Inverse permutation of the lifts by any element of the scheme fundamental
group acts on the coefficient functions of the actual stalk by the Stacks
character. The lift defining that character and the evaluation lift can differ. -/
theorem multiplierFibre_inverseAction (p z : P) (σ : EtaleFundamentalGroup _ (pt)) (v : stalk χ) :
    (value χ (σ⁻¹ • z)) v = ((scalarChar χ p) σ : R) * (value χ z) v := by
  let u := characterStalkLine r et χ f base v
  change u.val ((roots) (σ⁻¹ • z)) = _ * u.val ((roots) z)
  rw [multiplierFibre_root_smul r et f base p z σ⁻¹, u.property, map_inv]
  rfl

/-- The finite-ring linear equivalence to the underlying Stacks character
module. Evaluating at the translated lift gives its specified group action. -/
def multiplierFibre_characterEquiv [Finite R] (z : P) : (stalk χ) ≃ₗ[R] ULift.{1} R :=
  (value χ z).trans ULift.moduleEquiv.symm

theorem multiplierFibre_characterEquiv_action [Finite R] (p z : P)
    (σ : EtaleFundamentalGroup _ (pt)) (v : stalk χ) :
    multiplierFibre_characterEquiv r et f base χ (σ⁻¹ • z) v =
      (((characterContinuousModule R (scalarChar χ p)
        (Stacks.ArtinSchreier.isOpen_ker_artinSchreierCharacter L A r R χ (pt) p)).obj.obj.obj.ρ σ).asHom.hom
        (multiplierFibre_characterEquiv r et f base χ z v)) := by
  apply ULift.ext
  exact multiplierFibre_inverseAction r et f base χ p z σ v

omit [ConnectedSpace (Spec (.of A))] in
/-- With the same geometric lift, the actual sheaf coefficient map becomes
the original ring map on the Stacks character modules, including quotient maps. -/
theorem multiplierFibre_characterEquiv_change [Finite R] {S : Type} [CommRing S] [Finite S]
    (h : R →+* S) (η : AddChar L S) (coh : ∀ a, h (χ a) = η a) (z : P) (v : stalk χ) :
    (multiplierFibre_characterEquiv r et f base η z
      (changeCharacterStalk h r et χ η coh (sitePointOf f) v)).down =
      h (multiplierFibre_characterEquiv r et f base χ z v).down :=
  changeCharacterStalk_evaluate h r et χ η coh f base _ v

/-- The permutation formula computes the actual endomorphism of the project
stalk induced by an endomorphism of the geometric point. -/
theorem multiplierFibre_pointAction (p z : P) (a : GeometricPoint.Hom (pt) (pt))
    (σ : EtaleFundamentalGroup _ (pt)) (hσ : σ.asIso.hom = finiteEtaleFiberMap a)
    (v : stalk χ) :
    (value χ z) (((smallEtalePointHom _ a).sheafFiber (A := ModuleCat.{0} R)).app (ArtinSchreierTwist.characterSheaf r et χ) v) =
      ((scalarChar χ p) σ : R) * (value χ z) v := by
  let e := siteLiftsEquiv (k := L) f r et
  let u := smallEtalePointHom _ a
  let j := u.hom.app (siteObject L r et)
  have w (y : P) : j (e y) = e (σ • y) := by
    change e ((finiteEtaleFiberMap a).app _ y) = e (σ.asIso.hom.app _ y)
    rw [hσ]
  have inj : Function.Injective j := by
    intro s t
    obtain ⟨s,rfl⟩ := e.surjective s
    obtain ⟨t,rfl⟩ := e.surjective t
    rw [w,w]
    exact fun h ↦ congrArg e ((MulAction.injective σ) (e.injective h))
  have readAt (y : P) (b : stalk χ) : (value χ y) b =
      freeCoefficient (stalkToFree r et χ (sitePointOf f) b) (e y) := by
    change (characterStalkLine r et χ f base b).val (rootAtPoint r et f (e y)) = _
    simpa only [Equiv.symm_apply_apply] using
      characterStalkLine_value r et χ f base b (rootAtPoint r et f (e y))
  have act := ConcreteCategory.congr_hom (stalkToFree_pointMap r et χ u) v
  change stalkToFree r et χ (sitePointOf f) (u.sheafFiber.app (ArtinSchreierTwist.characterSheaf r et χ) v) =
    (ModuleCat.free R).map j (stalkToFree r et χ (sitePointOf f) v) at act
  have wz : j (e (σ⁻¹ • z)) = e z := by rw [w, smul_inv_smul]
  rw [← multiplierFibre_inverseAction r et f base χ p z σ v, readAt, readAt, act, ← wz]
  exact freeCoefficient_map j inj _ _

variable [Finite R] (B : BigEtaleSite.{0}) (hA : schemeSizeBelow B.cutoff (Spec (.of A)))
    (x : GeometricPoint (Spec (.of A))) (o : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover L A r))
    (t : finiteEtaleFiberFunctor (pt) ≅ finiteEtaleFiberFunctor x)
local notation "X" => Stacks.ArtinSchreier.specObject A B hA
local notation "M" => characterContinuousModule R (Stacks.ArtinSchreier.artinSchreierCharacter L A r χ x o)
  (Stacks.ArtinSchreier.isOpen_ker_artinSchreierCharacter L A r R χ x o)
local notation "AS" => Stacks.ArtinSchreier.artinSchreierLevelSheaf L A r R χ B hA x o

@[no_expose] def multiplierStacksStalkIso (t : finiteEtaleFiberFunctor (pt) ≅ finiteEtaleFiberFunctor x) :
    ((Scheme.pointSmallEtale (pt).hom).sheafFiber (A := ModuleCat.{1} R)).obj (AS) ≅ ModuleCat.of R (ULift.{1} R) :=
  lisseEtaleSheafModuleFiberIso B (X) x R (s := basePoint f) t (M)

/-- Compare the actual geometric stalk of the finite-coefficient Stacks
sheaf with the project stalk, allowing any reference point and path. -/
@[no_expose] def multiplierCharacterStalkEquiv
    (h : ∀ a : L, f (algebraMap L A a) = algebraMap L Ω a)
    (path : finiteEtaleFiberFunctor (pt) ≅ finiteEtaleFiberFunctor x) (z : P) :
    (stalk χ) ≃ₗ[R] (((Scheme.pointSmallEtale (pt).hom).sheafFiber (A := ModuleCat.{1} R)).obj (AS)) :=
  (multiplierFibre_characterEquiv r et f h χ z).trans
    (multiplierStacksStalkIso r f χ B hA x o path).toLinearEquiv.symm

def stalkEndomorphism {S : Scheme.{0}} {y : GeometricPoint S}
    {Λ : Type} [CommRing Λ] (a : GeometricPoint.Hom y y)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ((Scheme.pointSmallEtale y.hom).sheafFiber (A := ModuleCat.{u} Λ)).obj F ⟶
      ((Scheme.pointSmallEtale y.hom).sheafFiber (A := ModuleCat.{u} Λ)).obj F :=
  (smallEtalePointHom S a).sheafFiber.app F

set_option maxRecDepth 2048 in
/-- On a Stacks character sheaf the geometric-point endomorphism acts by
the transported fundamental-group character on the entire stalk. -/
theorem lisseCharacterStalk_scalar {Y : B.Scheme} [ConnectedSpace Y.obj]
    {x y : GeometricPoint Y.obj} (path : finiteEtaleFiberFunctor y ≅ finiteEtaleFiberFunctor x)
    (θ : EtaleFundamentalGroup Y.obj x →* Rˣ) (opn : IsOpen (θ.ker : Set (EtaleFundamentalGroup Y.obj x)))
    (a : GeometricPoint.Hom y y) (σ : EtaleFundamentalGroup _ y) (hσ : σ.asIso.hom = finiteEtaleFiberMap a) :
    let N := characterContinuousModule R θ opn
    let F := (lisseEtaleSheaf B Y x R).obj N
    ∀ w, (stalkEndomorphism a F).hom w = (θ (etaleFundamentalGroupMulEquiv path σ) : R) • w := by
  intro N F w
  let b := (lisseEtaleSheafModuleFiberIso B Y x R path N).toLinearEquiv
  apply b.injective
  rw [b.map_smul]
  exact ConcreteCategory.congr_hom (sheafFiber_comp_lisseEtaleSheafModuleFiberIso_hom
    B Y x R path a σ hσ N) w

include base in
/-- Taking the chosen geometric point as reference, both actual stalk
endomorphisms multiply by the character of that very same lift. -/
theorem multiplierCharacterStalk_scalar (p : P) (a : GeometricPoint.Hom (pt) (pt))
    (σ : EtaleFundamentalGroup _ (pt)) (hσ : σ.asIso.hom = finiteEtaleFiberMap a) :
    let c : R := (scalarChar χ p) σ
    let F := Stacks.ArtinSchreier.artinSchreierLevelSheaf L A r R χ B hA (pt) p
    (∀ v, (stalkEndomorphism a (ArtinSchreierTwist.characterSheaf r et χ)).hom v = c • v) ∧
    (∀ w, (stalkEndomorphism a F).hom w = c • w) := by
  intro c F
  constructor
  · intro v
    apply (characterStalkEvaluation r et χ f base ((roots) p)).injective
    rw [map_smul]
    exact multiplierFibre_pointAction r et f base χ p p a σ hσ v
  · let θ := scalarChar χ p
    let opn := Stacks.ArtinSchreier.isOpen_ker_artinSchreierCharacter L A r R χ (pt) p
    have h := lisseCharacterStalk_scalar (R := R) B (Y := X) (x := pt) (y := pt)
      (Iso.refl _) θ opn a σ hσ
    have eq : etaleFundamentalGroupMulEquiv (Iso.refl (finiteEtaleFiberFunctor (pt))) σ = σ := by
      apply Aut.ext
      ext Y y
      rfl
    intro w
    exact (h w).trans (congrArg (fun u ↦ (θ u : R) • w) eq)

end DimensionGrowth.BettiPhaseGraph
