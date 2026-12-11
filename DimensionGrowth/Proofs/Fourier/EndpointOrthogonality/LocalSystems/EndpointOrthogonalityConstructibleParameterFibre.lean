/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCanonicalSelectorStability
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallBoundaryShift
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneTorsionFibreLocalization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityMaskedParameterIntegration

/-! Constructible parameter cuts preserve relative compact vanishing and
scalar-fixedness without an open or small-boundary hypothesis. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleBaseChange EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X B : Scheme.{0}} (f : X ⟶ B) (C : TauCeti.Compactification f)
    (T : OpenClosedCut B) (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "S" => (T.pull f).selector R
local notation "H" q:arg => chartCompactHigherImage C R q
local notation "pb" u:arg => arithmeticPullback u (M)
local notation "ex" u:arg => extensionByZero u R

/-- On one geometric fibre either the pullback of the parameter tree retains
the entire compact cohomology or it vanishes, simultaneously for every
torsion coefficient and every degree. All isomorphisms are module-linear. -/
theorem parameterCut_compactStalk {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ B) :
    (∀ (F : ModSheaf X R) (m : ℕ),0 < m → m • 𝟙 F = 0 → ∀ q,
      Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj ((H q).obj ((S).obj F)) ≅
        (Scheme.pointSmallEtale s).sheafFiber.obj ((H q).obj F))) ∨
    (∀ (F : ModSheaf X R) (m : ℕ),0 < m → m • 𝟙 F = 0 → ∀ q,
      IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((H q).obj ((S).obj F)))) := by
  classical
  let p := pullback.fst C.p s
  let i := pullback.snd C.j p
  let v := pullback.fst C.j p
  let e := extensionByZeroArithmeticIso (IsPullback.of_hasPullback C.j p) R
  have constant (x : (pullback C.j p : Scheme.{0})) : f (v x)=s default := by
    have a := congrArg (fun u : pullback C.j p ⟶ C.Xbar ↦ u x) (pullback.condition (f:=C.j) (g:=p))
    have b := congrArg (fun u : pullback C.p s ⟶ B ↦ u (i x)) (pullback.condition (f:=C.p) (g:=s))
    calc
      _ = C.p (C.j (v x)) := (congrArg (fun u : X ⟶ B ↦ u (v x)) C.obj.ι_π).symm
      _ = _ := (congrArg C.p a).trans (b.trans (congrArg s (Subsingleton.elim _ default)))
  have tests (O : X.Opens) (hy : O ∈ (T.pull f).opens) : (∀ x,v x ∈ O) ∨ (∀ x,v x ∉ O) := by
    rw [OpenClosedCut.opens_pull] at hy
    obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hy
    by_cases h : s default ∈ U
    · refine .inl fun x ↦ ?_
      change f (v x) ∈ U
      rwa [constant]
    · refine .inr fun x ↦ ?_
      change f (v x) ∉ U
      rwa [constant]
  let Γ := (sheafSections (pullback C.p s).smallEtaleTopology (M)).obj (Opposite.op (baseObject _))
  have : (ex C.j).Additive := (extensionByZeroAdjunction C.j).left_adjoint_additive
  have cmp (F : ModSheaf X R) (m : ℕ) (pos : 0 < m) (ann : m • 𝟙 F = 0) (q : ℕ) :
      Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj ((H q).obj F) ≅
        (Γ.rightDerived q).obj ((ex i).obj ((pb v).obj F))) := by
    let b := stalkToFibre C.p ((ex C.j).obj F) s q
    have : IsIso b := stalkToFibre_isIso_of_stacks095T C.p s (properBaseChange_of_curves properCurveBaseChange C.p) _
      m pos (coefficientAnnihilator_map (ex C.j) ann) q
    exact ⟨asIso b ≪≫ (Γ.rightDerived q).mapIso (e.app F)⟩
  rcases (T.pull f).selector_on R v tests with ⟨_,on⟩ | ⟨_,off⟩
  · left
    intro F m pos ann q
    exact ⟨(cmp _ m pos (coefficientAnnihilator_map (S) ann) q).some ≪≫
      (Γ.rightDerived q).mapIso ((ex i).mapIso (on F).some) ≪≫ (cmp F m pos ann q).some.symm⟩
  · right
    intro F m pos ann q
    exact ((Γ.rightDerived q).map_isZero ((ex i).map_isZero (off F))).of_iso
      (cmp _ m pos (coefficientAnnihilator_map (S) ann) q).some

/-- Relative concentration outside the free-space degree survives any
parameter constructible tree, level by level in the original coefficient tower. -/
theorem parameterCut_compactHigher_zero (F : ModSheaf X R) (m : ℕ) (pos : 0 < m)
    (ann : m • 𝟙 F = 0) (q : ℕ) (off : IsZero ((H q).obj F)) : IsZero ((H q).obj ((S).obj F)) := by
  apply geometricStalks_conservative.isZero_iff.mpr
  intro x
  rcases parameterCut_compactStalk f C T R (geometricPoint x) with a|b
  · exact (((geometricStalks B R x).map_isZero off)).of_iso (a F m pos ann q).some
  · exact b F m pos ann q

/-- Every scalar which fixed the uncut relative image acts identically
on any parameter-selected compact higher image. -/
theorem parameterCut_compactHigher_fixed (F : ModSheaf X R) (m : ℕ) (pos : 0 < m)
    (ann : m • 𝟙 F = 0) (q : ℕ) (r : R) (fixed : r • 𝟙 ((H q).obj F)=𝟙 _) :
    r • 𝟙 ((H q).obj ((S).obj F))=𝟙 _ := by
  apply geometricStalks_conservative.jointlyFaithful.map_injective
  intro x
  let Φ := geometricStalks B R x
  have : Φ.Linear R := moduleSheafFibreLinear R (Scheme.pointSmallEtale (geometricPoint x))
  rcases parameterCut_compactStalk f C T R (geometricPoint x) with a|b
  · change Φ.map _=Φ.map _
    rw [Functor.map_smul,Φ.map_id]
    apply fixedScalarUnderIso (L:=R) (a F m pos ann q).some.symm
    simpa only [Functor.map_smul,Φ.map_id] using congrArg Φ.map fixed
  · exact (b F m pos ann q).eq_of_src _ _

end DimensionGrowth.EndpointOrthogonality
