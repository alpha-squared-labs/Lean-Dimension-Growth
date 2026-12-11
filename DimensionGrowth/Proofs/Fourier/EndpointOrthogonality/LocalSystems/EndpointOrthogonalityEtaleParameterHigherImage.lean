/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterBaseChange

/-! Higher direct images commute with étale changes of parameter in the
Cartesian square of the chosen proper compactification of the standard line. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Abelian A] [Abelian C] [Abelian D] [EnoughInjectives A] [EnoughInjectives C]
  (P : A ⥤ C) [P.Additive] [P.PreservesHomology] [P.PreservesInjectiveObjects]
  (Q : C ⥤ D) [Q.Additive]

private def parameterResolution (X : A) : InjectiveResolution (P.obj X) :=
  let I := InjectiveResolution.of X
  { cocomplex := (P.mapHomologicalComplex _).obj I.cocomplex
    injective n := P.injective_obj (I.cocomplex.X n)
    ι := (singleMapHomologicalComplex P _ _).inv.app X ≫ (P.mapHomologicalComplex _).map I.ι }

private def derivedAfterRestriction (d : ℕ) :
    (P ⋙ Q).rightDerived d ≅ P ⋙ Q.rightDerived d := by
  let I := fun (X : A) ↦ InjectiveResolution.of X
  let J := parameterResolution P
  let e := fun (X : A) ↦ (I X).isoRightDerivedObj (P ⋙ Q) d ≪≫ ((J X).isoRightDerivedObj Q d).symm
  refine NatIso.ofComponents e fun {X Y} h ↦ ?_
  let m := InjectiveResolution.desc h (I Y) (I X)
  let n := (P.mapHomologicalComplex _).map m
  have aug : (J X).ι ≫ n = (CochainComplex.single₀ C).map (P.map h) ≫ (J Y).ι := by
    dsimp only [J, parameterResolution, n]
    rw [Category.assoc, ← Functor.map_comp, InjectiveResolution.desc_commutes, Functor.map_comp]
    exact ((singleMapHomologicalComplex P _ _).inv.naturality_assoc h _).symm
  have comm : (J X).ι.f 0 ≫ n.f 0 = P.map h ≫ (J Y).ι.f 0 := by
    simpa using congr($(aug).f 0)
  have s := InjectiveResolution.isoRightDerivedObj_hom_naturality h (I X) (I Y) m
    (InjectiveResolution.desc_commutes_zero ..) (P ⋙ Q) d
  have t := InjectiveResolution.isoRightDerivedObj_inv_naturality (P.map h) (J X) (J Y) n comm Q d
  exact (CommSq.vert_comp (CommSq.mk s) (CommSq.mk t.symm)).w
end

variable {U X V Y : Scheme.{0}} {j : U ⟶ X} {i : V ⟶ Y} [Etale j]
  {v : V ⟶ U} {f : Y ⟶ X} (square : IsPullback v i j f) (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ

/-- All higher étale direct images commute with restriction to an étale parameter
scheme, naturally in the original coefficient sheaf. -/
@[no_expose] def etaleParameterHigherIso (d : ℕ) :
    (EtaleBaseChange.push f Λ).rightDerived d ⋙ arithmeticPullback j M ≅
    arithmeticPullback i M ⋙ (EtaleBaseChange.push v Λ).rightDerived d := by
  have : Etale i := MorphismProperty.of_isPullback (P := @Etale) square inferInstance
  have := EtaleNearbyCycles.pullback_finiteLimits (R:=Λ) i
  have := EtaleNearbyCycles.pullback_finiteLimits (R:=Λ) j
  have := etalePullback_preservesInjectives i Λ
  exact EtaleBaseChange.exactPostcomp _ _ _ (etaleParameterPushIso Λ square) d ≪≫
    derivedAfterRestriction _ _ d

open ArtinSchreierTwist
variable (K S : Type) [CommRing K] [CommRing S] [Algebra K S]
local notation "π" W:arg => Spec.map (CommRingCat.ofHom (Polynomial.C : W →+* Polynomial W))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))
variable (T : TauCeti.Compactification (π K)) {k Λ : Type} [Field k] [Fintype k] [CommRing Λ]
  [Nontrivial K] [Nontrivial S] [Algebra k K] [Algebra k S] [IsScalarTower k K S] (ψ : AddChar k Λ)
local notation "L" A:arg => characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial A) Polynomial.X).1 ψ
local notation "W" => standardLineBaseCompactification K S T

/-- For an étale parameter algebra, the compactified normalized Artin–Schreier
character commutes with base change in every cohomological degree. -/
def standardLineHigherEtaleIso [Etale g] (d : ℕ) :
    (arithmeticPullback g (ModuleCat.{0} Λ)).obj
      (((EtaleBaseChange.push T.p Λ).rightDerived d).obj ((extensionByZero T.j Λ).obj (L K))) ≅
    ((EtaleBaseChange.push (W).p Λ).rightDerived d).obj ((extensionByZero (W).j Λ).obj (L S)) :=
  (etaleParameterHigherIso (IsPullback.of_hasPullback T.p g).flip Λ d).app _ ≪≫
    ((EtaleBaseChange.push (W).p Λ).rightDerived d).mapIso (standardLineCompactPullback K S T ψ)

/-- In a vanishing degree the actual resolution base-change map is an isomorphism
over every étale parameter algebra. -/
theorem standardLineHigherComparison_isIso_of_etale [Etale g] (d : ℕ)
    (scalar : IsZero (((EtaleBaseChange.push T.p Λ).rightDerived d).obj ((extensionByZero T.j Λ).obj (L K)))) :
    IsIso (standardLineHigherComparison K S T ψ d) := by
  have src := (arithmeticPullback g (ModuleCat.{0} Λ)).map_isZero scalar
  have tgt := src.of_iso (standardLineHigherEtaleIso K S T ψ d).symm
  exact ⟨⟨0, src.eq_of_src _ _, tgt.eq_of_src _ _⟩⟩

end DimensionGrowth.EndpointOrthogonality
