/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.FiniteTypeContinuousModuleAbelian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantExtensions
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductor

/-! Short exact sequences of continuous residual generic representations
descend on the same punctured line, with their original coefficient field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open Stacks.ConstantSheaf Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 900000
variable {S K : Type} [Field S] [Finite S] [Field K] {U : Scheme.{0}} [IrreducibleSpace U]
    {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z] [Module S V] [Module S W] [Module S Z]
    {ρ : Representation S (GeometricGroup K) V} {σ : Representation S (GeometricGroup K) W}
    {τ : Representation S (GeometricGroup K) Z}
local notation "site" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X" => (site).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "η" => curveGeometricGenericPoint K j
local notation "π" => curveGenericMonodromy K j
local notation "G" => EtaleFundamentalGroup U (η)
local notation "P" => ftlcProperty U S
local notation "D" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (site) (X) (η) S
local notation "M" A:arg => (D).functor.obj ⟨liftedResidualSystem (A).F,(A).lisse⟩
local notation "forgetAction" => finiteTypeContinuousModuleι S (G) ⋙ continuousModuleToModuleCat S (G)
local notation "liftSheaf" => sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)

private def monodromyMap (A : GenericCurveLocalSystem K j ρ) (B : GenericCurveLocalSystem K j σ)
    (f : V →ₗ[S] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) : (M A) ⟶ (M B) := by
  let a := A.linearFibre
  let b := B.linearFibre
  let m := b.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap
  refine ObjectProperty.homMk ((homEquiv S (G) (M A).obj (M B).obj).symm ⟨m,?_⟩)
  intro h y
  obtain ⟨g,rfl⟩ := curveGenericMonodromy_surjective K j h
  obtain ⟨v,rfl⟩ := a.surjective y
  change b (f (a.symm _)) = _
  rw [← A.linearEquivariant g v]
  change b (f (a.symm (a (ρ g v)))) =
    ((M B).obj.obj.obj.ρ ((π) g)).asHom.hom (b (f (a.symm (a v))))
  rw [a.symm_apply_apply, a.symm_apply_apply, hf, B.linearEquivariant]

private theorem monodromyMap_apply (A : GenericCurveLocalSystem K j ρ) (B : GenericCurveLocalSystem K j σ)
    (f : V →ₗ[S] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) (v : V) :
    (forgetAction).map (monodromyMap A B f hf) (A.linearFibre v) = B.linearFibre (f v) := by
  change B.linearFibre (f (A.linearFibre.symm (A.linearFibre v))) = _
  rw [A.linearFibre.symm_apply_apply]

/-- The sheaf map induced by the equivariant linear map at the
coordinate geometric generic point. -/
@[no_expose] def GenericCurveLocalSystem.map (A : GenericCurveLocalSystem K j ρ) (B : GenericCurveLocalSystem K j σ)
    (f : V →ₗ[S] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) : A.F ⟶ B.F :=
  (liftSheaf).preimage ((D).functor.preimage (monodromyMap A B f hf)).hom

omit [Finite S] in
private theorem moduleSequence_of_fibres {C : Type*} [Category* C] [Abelian C] (H : C ⥤ ModuleCat.{1} S)
    [H.Faithful] [H.PreservesZeroMorphisms] {A B L : C} (a : V ≃ₗ[S] H.obj A)
    (b : W ≃ₗ[S] H.obj B) (c : Z ≃ₗ[S] H.obj L) (f : V →ₗ[S] W) (g : W →ₗ[S] Z)
    (u : A ⟶ B) (v : B ⟶ L) (hf : ∀ x, H.map u (a x) = b (f x)) (hg : ∀ y, H.map v (b y) = c (g y))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g) :
    ∃ zero : u ≫ v = 0, (ShortComplex.mk u v zero).ShortExact := by
  have zero : u ≫ v = 0 := by
    apply H.map_injective
    rw [H.map_comp, H.map_zero]
    ext t
    obtain ⟨x,rfl⟩ := a.surjective t
    change H.map v (H.map u (a x)) = 0
    rw [hf, hg, (ex (f x)).mpr ⟨x,rfl⟩, map_zero]
  refine ⟨zero, ShortExact.reflects_shortExact_of_faithful H ?_⟩
  let T := (ShortComplex.mk u v zero).map H
  change T.ShortExact
  apply ShortComplex.ShortExact.mk'
  · apply (T.moduleCat_exact_iff).mpr
    intro y hy
    obtain ⟨t,rfl⟩ := b.surjective y
    have eq : c (g t) = 0 := (hg t).symm.trans hy
    obtain ⟨x,hx⟩ := (ex t).mp ((c.map_eq_zero_iff).mp eq)
    exact ⟨a x,(hf x).trans (congrArg b hx)⟩
  · apply (ModuleCat.mono_iff_injective T.f).mpr
    intro x y eq
    obtain ⟨s,rfl⟩ := a.surjective x
    obtain ⟨t,rfl⟩ := a.surjective y
    exact congrArg a (inj (b.injective ((hf s).symm.trans (eq.trans (hf t)))))
  · apply (ModuleCat.epi_iff_surjective T.g).mpr
    intro z
    obtain ⟨t,rfl⟩ := c.surjective z
    obtain ⟨y,rfl⟩ := onto t
    exact ⟨b y, hg y⟩

private theorem reflectSequence {C D' : Type*} [Category* C] [Category* D'] [Abelian C] [Abelian D']
    (H : C ⥤ D') [H.Faithful] [H.PreservesZeroMorphisms] {A B L : C} (u : A ⟶ B) (v : B ⟶ L)
    {f : H.obj A ⟶ H.obj B} {g : H.obj B ⟶ H.obj L} (fu : H.map u = f) (gv : H.map v = g)
    (zero : f ≫ g = 0) (hs : (ShortComplex.mk f g zero).ShortExact) :
    ∃ z : u ≫ v = 0, (ShortComplex.mk u v z).ShortExact := by
  have z : u ≫ v = 0 := H.map_injective (by rw [H.map_comp,H.map_zero,fu,gv,zero])
  refine ⟨z, ShortExact.reflects_shortExact_of_faithful H ?_⟩
  subst f
  subst g
  exact hs

/-- A short exact sequence in the generic representation gives a short
exact sequence of the actual small residual sheaves with those maps. -/
theorem GenericCurveLocalSystem.map_shortExact (A : GenericCurveLocalSystem K j ρ) (B : GenericCurveLocalSystem K j σ)
    (C : GenericCurveLocalSystem K j τ) (f : V →ₗ[S] W) (g : W →ₗ[S] Z)
    (ef : ∀ h x, f (ρ h x) = σ h (f x)) (eg : ∀ h y, g (σ h y) = τ h (g y))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g) :
    ∃ z : A.map B f ef ≫ B.map C g eg = 0, (ShortComplex.mk (A.map B f ef) (B.map C g eg) z).ShortExact := by
  have : (P).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} U.smallEtaleTopology S
  have : (forgetAction).Faithful := ⟨by
    intro A₀ B₀ a b h
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    exact h⟩
  have : (forgetAction).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let F := (D).functor
  let u := monodromyMap A B f ef
  let v := monodromyMap B C g eg
  obtain ⟨zero,hs⟩ := moduleSequence_of_fibres (forgetAction) A.linearFibre B.linearFibre C.linearFibre f g
    u v (monodromyMap_apply A B f ef) (monodromyMap_apply B C g eg) inj ex onto
  let u' := F.preimage u
  let v' := F.preimage v
  obtain ⟨z,ht⟩ := reflectSequence F u' v' (F.map_preimage u) (F.map_preimage v) zero hs
  have := (P).preservesFiniteLimits_ι_of_isWeakSerreClass
  have := (P).preservesFiniteColimits_ι_of_isWeakSerreClass
  let T := (ShortComplex.mk u' v' z).map (P).ι
  exact reflectSequence (liftSheaf) (A.map B f ef) (B.map C g eg)
    ((liftSheaf).map_preimage u'.hom) ((liftSheaf).map_preimage v'.hom) T.zero (ht.map_of_exact (P).ι)

variable [IsAlgClosed K] [NeZero (2 : K)] [CharP S 2]

/-- Finiteness and additivity of compact Euler characteristic on an
exact sequence of the original continuous generic representations. -/
theorem GenericCurveLocalSystem.compactEuler_exact (A : GenericCurveLocalSystem K j ρ)
    (B : GenericCurveLocalSystem K j σ) (C : GenericCurveLocalSystem K j τ) (f : V →ₗ[S] W) (g : W →ₗ[S] Z)
    (ef : ∀ h x, f (ρ h x) = σ h (f x)) (eg : ∀ h y, g (σ h y) = τ h (g y))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g)
    (left : ∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj A.F))
    (right : ∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj C.F)) :
    (∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj B.F)) ∧
      B.compactEuler = A.compactEuler + C.compactEuler := by
  obtain ⟨z,hs⟩ := A.map_shortExact B C f g ef eg inj ex onto
  exact moduleCurveEuler_shortExact K j (ShortComplex.mk _ _ z) hs left right

open EllipticArtinSchreier ArtinSchreierInfinity
variable [FiniteDimensional S V] [FiniteDimensional S W] [FiniteDimensional S Z]

/-- The finite-coefficient curve formula is closed under extensions.
The same generic maps compute the compact Euler characteristic, rank
and upper-numbering Swan conductor at every given puncture. -/
theorem GenericCurveLocalSystem.eulerPoincare_exact (A : GenericCurveLocalSystem K j ρ)
    (B : GenericCurveLocalSystem K j σ) (C : GenericCurveLocalSystem K j τ) (f : V →ₗ[S] W) (g : W →ₗ[S] Z)
    (ef : ∀ h x, f (ρ h x) = σ h (f x)) (eg : ∀ h y, g (σ h y) = τ h (g y))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g)
    (left : ∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj A.F))
    (right : ∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj C.F))
    (O : punctures K j → ValuationSubring (GenericPoint K)) [Fintype (punctures K j)]
    (wild : ∀ x t, 0 < t → Nonempty (InertiaQuotient σ (upperAt (RatFunc K) (O x) t)))
    (finite : ∀ x, coefficientSwan (O x) σ < ⊤)
    (first : A.eulerPoincare O) (last : C.eulerPoincare O) :
    (∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj B.F)) ∧ B.eulerPoincare O := by
  obtain ⟨middle,euler⟩ := A.compactEuler_exact B C f g ef eg inj ex onto left right
  refine ⟨middle,?_⟩
  have conductor (x) := coefficientSwan_exact (O x) ρ σ τ f g ef eg inj ex onto (wild x)
  have realConductor (x) : (coefficientSwan (O x) σ).toReal =
      (coefficientSwan (O x) ρ).toReal + (coefficientSwan (O x) τ).toReal := by
    have h := finite x
    rw [conductor,ENNReal.add_lt_top] at h
    rw [conductor,ENNReal.toReal_add h.1.ne h.2.ne]
  unfold GenericCurveLocalSystem.eulerPoincare at first last ⊢
  rw [euler, Int.cast_add, first, last, rank_exact f g inj ex onto, Nat.cast_add]
  simp only [realConductor,Finset.sum_add_distrib]
  ring

end DimensionGrowth.Fourier
