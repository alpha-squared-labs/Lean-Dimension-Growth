/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricFiniteRing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveParameterTateLine
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperComparisonUnderlying

/-! For the surviving compact group the degree-two proper comparison suffices
on its own. It makes the previously constructed Tate subsheaf the entire
relative group. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}

private theorem constantMono_isIso {X : Scheme.{0}} (A : Ab) [Finite A]
    {F : Sheaf X.smallEtaleTopology Ab} (u : (constantSheaf X.smallEtaleTopology Ab).obj A ⟶ F)
    [Mono u] (e : F ≅ (constantSheaf X.smallEtaleTopology Ab).obj A) : IsIso u := by
  let s (x : X) := geometricPoint x
  have pts := Scheme.isConservative_pointSmallEtale s (by
    ext x
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨x,default,geometricPoint_image x⟩)
  apply ((pts.jointlyReflectIsomorphisms Ab).isIso_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  let Φ := Scheme.pointSmallEtale (s x)
  let z := Φ.sheafFiber.map u
  let v := Φ.sheafFiberConstantSheafIso A
  let w := Φ.sheafFiber.mapIso e ≪≫ v
  let α := v.addCommGroupIsoToAddEquiv
  let β := w.addCommGroupIsoToAddEquiv
  have : Finite (Φ.sheafFiber.obj ((constantSheaf X.smallEtaleTopology Ab).obj A) : Ab) :=
    Finite.of_equiv A α.symm.toEquiv
  have inj := (AddCommGrpCat.mono_iff_injective z).mp inferInstance
  exact (ConcreteCategory.isIso_iff_bijective z).mpr
    ⟨inj,(Finite.injective_iff_surjective_of_equiv (α.trans β.symm).toEquiv).mp inj⟩

variable (K : Type) [Field K] [IsAlgClosed K] (S : Type) [CommRing S] [Algebra K S]
    {Λ : Type} [CommRing Λ] (m : ℕ) (unit : (m : K) ≠ 0) (h : ZMod m →+* Λ)
    (N : ModuleCat.{0} Λ) [Finite N]
local notation "M" => ModuleCat.{0} Λ
local notation "B" A:arg => Spec (.of A)
local notation "T" => standardLineProjectiveCompactification K
local notation "W" => standardLineBaseCompactification K S (T)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => pullback.fst (T).p (g)
local notation "U" => forget₂ M Ab
local notation "C" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj N
local notation "CA" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) Ab).obj ((U).obj N)
local notation "E" => (extensionByZero (T).j Λ).obj (C (B (Polynomial K)))
local notation "H" d:arg => (chartCompactHigherImage (W) Λ d).obj (C (B (Polynomial S)))
local notation "cmp" d:arg => largeAbelianProperComparison (T).p (g) (a) (W).p (E) d

private def compactGeometricTopAbelian :
    underlyingAbelian ((chartCompactHigherImage (T) Λ 2).obj (C (B (Polynomial K)))) ≅ CA (B K) := by
  let F := (chartCompactHigherImage (T) Λ 2).obj (C (B (Polynomial K)))
  let V := (Scheme.pointSmallEtale (𝟙 (B K))).sheafFiber.obj F
  exact (sheafCompose (B K).smallEtaleTopology (U)).mapIso ((geometricPointConstantModule K Λ).app F).symm ≪≫
    constantUnderlyingAbelian (X := (B K)) V ≪≫ (constantSheaf _ Ab).mapIso (closedFiniteRing_compactTopStalk K m unit h N)

private def compactModelCoefficients : (arithmeticPullback (a) M).obj (E) ≅
    (extensionByZero (W).j Λ).obj (C (B (Polynomial S))) :=
  (extensionByZeroArithmeticIso (standardLineOpenCartesian K S (T)) Λ).app _ ≪≫
    (extensionByZero (W).j Λ).mapIso (arithmeticPullbackConstant M _ N)

/-- One degree of the Stacks theorem, for the single compactified scalar
coefficient sheaf, gives the whole additive top sheaf on every base. -/
@[no_expose] def compactTate_topIsoOfProper (proper : cmp 2) : underlyingAbelian (H 2) ≅ CA (B S) :=
  (sheafCompose (B S).smallEtaleTopology (U)).mapIso
    (((push (W).p Λ).rightDerived 2).mapIso (compactModelCoefficients K S N).symm) ≪≫
    (moduleHigherUnderlying_of_largeComparison (T).p (g) (a) (W).p (E) 2 proper).symm ≪≫
    (arithmeticPullback (g) Ab).mapIso (compactGeometricTopAbelian K m unit h N) ≪≫
    arithmeticPullbackConstant Ab (g) _

include h in
/-- In finite type the previously constructed actual Tate class generates
the relative sheaf, as soon as the scalar compactified model satisfies the
degree-two proper comparison. -/
theorem compactTate_parameterMap_isIso [LocallyOfFiniteType (g)] (proper : cmp 2) (ann : ∀ x : N, m • x = 0) :
    IsIso (compactTate_parameterMap K m unit N ann S) := by
  have := compactTate_parameterMap_mono K m unit N ann S
  exact constantMono_isIso ((U).obj N) _ (compactTate_topIsoOfProper K S m unit h N proper)

end DimensionGrowth.EndpointOrthogonality
