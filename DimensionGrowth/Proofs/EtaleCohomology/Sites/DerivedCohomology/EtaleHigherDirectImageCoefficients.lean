/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineHigherUniverse
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAcyclicResolutionComparison
public import StacksFrontier.Algebra.Homology.DerivedCategory.QuasiIsoMapOfRightDerivedVanishing
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting

/-! Canonical change of coefficients for higher direct images on the small
étale site. The forgetful functor takes injectives to acyclic abelian sheaves.
This also holds after lifting to the coefficient universe of Stacks Tag 095T. -/

public noncomputable section
open CategoryTheory Limits ZeroObject HomologicalComplex CochainComplex
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
  [Abelian C] [Abelian D] [Abelian A] [Abelian B] [EnoughInjectives C] [EnoughInjectives A]
  (T : C ⥤ D) (V : D ⥤ B) (U : C ⥤ A) (G : A ⥤ B)
  [T.Additive] [V.Additive] [U.Additive] [G.Additive]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits G]

private theorem map_quasiIso_acyclicTerms {K L : CochainComplex A ℕ} (f : K ⟶ L) [QuasiIso f]
    (k : ∀ i n, 0 < n → IsZero ((G.rightDerived n).obj (K.X i)))
    (l : ∀ i n, 0 < n → IsZero ((G.rightDerived n).obj (L.X i))) :
    QuasiIso ((G.mapHomologicalComplex _).map f) := by
  let e := ComplexShape.embeddingUpNat
  have extAcyclic {J : CochainComplex A ℕ}
      (acyc : ∀ i n, 0 < n → IsZero ((G.rightDerived n).obj (J.X i))) (i : ℤ) (n : ℕ) (hn : 0 < n) :
      IsZero ((G.rightDerived n).obj ((J.extend e).X i)) := by
    by_cases h : ∃ a, e.f a = i
    · obtain ⟨a,ha⟩ := h
      exact (acyc a n hn).of_iso ((G.rightDerived n).mapIso (J.extendXIso e ha))
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact (G.isZero_rightDerived_obj_injective_succ n (0 : A)).of_iso
        ((G.rightDerived (n+1)).mapIso (J.isZero_extend_X e i (fun a ha ↦ h ⟨a,ha⟩)).isoZero)
  have := G.quasiIso_mapHomologicalComplex_of_isZero_rightDerived (extendMap f e)
    ⟨0, inferInstance⟩ ⟨0, inferInstance⟩ (extAcyclic k) (extAcyclic l)
  have hc : QuasiIso ((G.mapHomologicalComplex _).map (extendMap f e) ≫ (mapExtendIso G L e).hom) := inferInstance
  rw [mapExtendIso_hom_naturality] at hc
  exact (quasiIso_extendMap_iff _ e).1 (quasiIso_of_comp_left (mapExtendIso G K e).hom _)

/-- An ordinary comparison isomorphism induces an isomorphism of the chosen
derived squares if the coefficient functor takes injectives to acyclic objects. -/
theorem deriveSquare_isIso_of_acyclic (e : T ⋙ V ≅ U ⋙ G)
    (acyc : ∀ (I : C) [Injective I], ∀ n, 0 < n → IsZero ((G.rightDerived n).obj (U.obj I))) (q : ℕ) :
    IsIso (deriveSquare e.hom q) := by
  have comp (F : C) (I : InjectiveResolution F) (J : InjectiveResolution (U.obj F))
      (u : (U.mapHomologicalComplex _).obj I.cocomplex ⟶ J.cocomplex) [QuasiIso u] :
      QuasiIso ((G.mapHomologicalComplex _).map u) := by
    apply map_quasiIso_acyclicTerms G u (fun i ↦ acyc (I.cocomplex.X i))
    intro i n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact G.isZero_rightDerived_obj_injective_succ n (J.cocomplex.X i)
  let s := isoOfAcyclicResolutions T V U G e comp q
  have eq : s.hom = deriveSquare e.hom q := rfl
  rw [← eq]
  infer_instance
end DimensionGrowth.EtaleBaseChange.DerivedComparison

open AlgebraicGeometry
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections DerivedComparison EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (p : X ⟶ Y)
local notation "Ab" => AddCommGrpCat.{0}
local notation "M" => ModuleCat.{0} R
local notation "coeff" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (forget₂ M Ab)
attribute [local instance] forgetSheafHomology
local instance forgetLimits (Z : Scheme.{0}) : PreservesFiniteLimits (coeff Z) := Functor.preservesFiniteLimits_of_preservesHomology _
local instance forgetColimits (Z : Scheme.{0}) : PreservesFiniteColimits (coeff Z) := Functor.preservesFiniteColimits_of_preservesHomology _
local instance forgetAdditive (Z : Scheme.{0}) : (coeff Z).Additive := ⟨by intros; rfl⟩

/-- The actual derived comparison for forgetting the scalar action on the
small étale higher direct image is invertible in every degree. -/
theorem higherForget_isIso (q : ℕ) :
    IsIso (deriveSquare (T := push p R) (B := abelianEtalePush p) (U := coeff X) (V := coeff Y) (𝟙 _) q) := by
  apply deriveSquare_isIso_of_acyclic (push p R) (coeff Y) (coeff X) (abelianEtalePush p) (Iso.refl _)
  intro I _ n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ((coeff Y).map_isZero ((push p R).isZero_rightDerived_obj_injective_succ n I)).of_iso
    (moduleHigherUnderlyingIso p I (n+1)).symm

attribute [local instance] largeSheafify largeInjectives largePushAdditive liftSheafification
  liftInjectives liftLimits liftColimits liftAdditive
local notation "liftCoeff" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) AddCommGrpCat.uliftFunctor.{1,0}
local notation "largePush" => (etaleBaseChange p).sheafPushforwardContinuous
  AddCommGrpCat.{1} Y.smallEtaleTopology X.smallEtaleTopology

/-- The canonical derived coefficient comparison also identifies the original
module direct image with the one in the universe of Stacks Tag 095T. -/
theorem higherForgetLift_isIso (q : ℕ) :
    IsIso (deriveSquare (T := push p R) (B := largePush) (U := (coeff X) ⋙ (liftCoeff X))
      (V := (coeff Y) ⋙ (liftCoeff Y)) (𝟙 _) q) := by
  apply deriveSquare_isIso_of_acyclic (push p R) ((coeff Y) ⋙ (liftCoeff Y))
    ((coeff X) ⋙ (liftCoeff X)) (largePush) (Iso.refl _)
  intro I _ n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (moduleHigher_largeAbelian_zero_iff p I (n+1)).mp
    ((push p R).isZero_rightDerived_obj_injective_succ n I)

end DimensionGrowth.EtaleBaseChange
