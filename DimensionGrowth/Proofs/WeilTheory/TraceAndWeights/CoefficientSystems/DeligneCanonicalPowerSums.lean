/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalFibreWeights
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleClosureFrobenius

/-! Alternating power sums of a finite-dimensional canonical Frobenius
are unchanged by conjugation and additive on the actual selector biproduct. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier EtaleCompactSections BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "sp" => stacksCharacterLimit ι ψ

/-- The default is used only before finite-dimensionality has been established. -/
def compactFrobeniusRoots {V : ℕᵒᵖ ⥤ ModuleCat.{1} (Integral k)} (f : V ⟶ V) : Multiset ℂ :=
  open Classical in if _h : Module.Finite Coeff ((sp).obj V) then (((sp).map f).hom.charpoly.map ι).roots else 0

theorem compactFrobeniusRoots_eq {V : ℕᵒᵖ ⥤ ModuleCat.{1} (Integral k)} (f : V ⟶ V)
    [fin : Module.Finite Coeff ((sp).obj V)] : compactFrobeniusRoots ι ψ f = (((sp).map f).hom.charpoly.map ι).roots := by
  simp only [compactFrobeniusRoots,dite_eq_left fin]

theorem compactFrobeniusRoots_iso {V W : ℕᵒᵖ ⥤ ModuleCat.{1} (Integral k)} (f : V ⟶ V) (g : W ⟶ W) (e : V ≅ W)
    (comm : f ≫ e.hom = e.hom ≫ g) : compactFrobeniusRoots ι ψ f = compactFrobeniusRoots ι ψ g := by
  classical
  by_cases fin : Module.Finite Coeff ((sp).obj V)
  · have fw : Module.Finite Coeff ((sp).obj W) := Module.Finite.equiv ((sp).mapIso e).toLinearEquiv
    simpa only [compactFrobeniusRoots_eq] using stacksTowerRoots_congr ι ψ f g e comm
  · have fw : ¬ Module.Finite Coeff ((sp).obj W) := fun h ↦ fin (Module.Finite.equiv ((sp).mapIso e).symm.toLinearEquiv)
    simp only [compactFrobeniusRoots,dite_eq_right fin,dite_eq_right fw]

def alternatingRootPowers (d m : ℕ) (s : ℕ → Multiset ℂ) : ℂ :=
  ∑ i ∈ Finset.range (2*d+1), (-1:ℂ)^i * ((s i).map (·^m)).sum

theorem alternatingRootPowers_zero (d m : ℕ) : alternatingRootPowers d m (fun _ ↦ 0) = 0 := by
  simp [alternatingRootPowers]
theorem alternatingRootPowers_add (d m : ℕ) (s t : ℕ → Multiset ℂ) :
    alternatingRootPowers d m (fun i ↦ s i + t i) = alternatingRootPowers d m s + alternatingRootPowers d m t := by
  simp [alternatingRootPowers,Multiset.map_add,Multiset.sum_add,mul_add,Finset.sum_add_distrib]

variable {F Ω A : Type} [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [CommRing A]
    (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f))
    (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F=p^q) (D : ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) (Integral k))
local notation "X" => Spec (.of A)
local notation "up" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "Sh" => ModSheaf (X) (Λ)
local notation "Fr" i:arg => compactSupportSheafFrobenius (Λ) f J Ω p q card i
local notation "act" L:arg i:arg => Functor.whiskerLeft ((D ⋙ L) ⋙ (up)) (Fr i)
local notation "roots" L:arg i:arg => compactFrobeniusRoots ι ψ (act L i)
theorem compactFrobeniusRoots_pair (L V : Sh ⥤ Sh) (Q : ℝ) (i : ℤ)
    (l : hasWeightsAt ι ψ (act L i) Q i) (r : hasWeightsAt ι ψ (act V i) Q i) :
    (roots (constructiblePairFunctor L V) i) = (roots L i) + (roots V i) := by
  obtain ⟨fl,_⟩ := l
  obtain ⟨fr,_⟩ := r
  obtain ⟨fc,eq⟩ := cutPair_roots ι ψ (Ω:=Ω) f J p q card D L V i (s:=roots L i) (t:=roots V i)
    ⟨fl,(compactFrobeniusRoots_eq ..).symm⟩ ⟨fr,(compactFrobeniusRoots_eq ..).symm⟩
  exact (compactFrobeniusRoots_eq ι ψ (act (constructiblePairFunctor L V) i) (fin:=fc)).trans eq

theorem compactFrobeniusRoots_pair_of_finite (L V : Sh ⥤ Sh) (Q : ℝ) (i : ℤ)
    (whole : hasWeightsAt ι ψ (act (constructiblePairFunctor L V) i) Q i) :
    (roots (constructiblePairFunctor L V) i) = (roots L i) + (roots V i) := by
  let G := (Functor.whiskeringLeft ℕᵒᵖ (Sh) (Sh)).obj D ⋙ stacksTowerRealization (Ω:=Ω) f J i ι ψ
  let iso := biprod.uniqueUpToIso L V (pointwiseBinaryBicone.isBilimit L V)
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let e := (G.mapIso iso ≪≫ G.mapBiprod L V ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv
  have fw : Module.Finite Coeff (G.obj (constructiblePairFunctor L V)) := whole.choose
  have : Module.Finite Coeff (G.obj (pointwiseBinaryBicone L V).pt) := fw
  have fl : Module.Finite Coeff (G.obj L) := Module.Finite.of_injective (e.symm.toLinearMap.comp (LinearMap.inl Coeff (G.obj L) (G.obj V)))
    (e.symm.injective.comp (show Function.Injective (LinearMap.inl Coeff (G.obj L) (G.obj V)) from LinearMap.inl_injective))
  have fv : Module.Finite Coeff (G.obj V) := Module.Finite.of_injective (e.symm.toLinearMap.comp (LinearMap.inr Coeff (G.obj L) (G.obj V)))
    (e.symm.injective.comp (show Function.Injective (LinearMap.inr Coeff (G.obj L) (G.obj V)) from LinearMap.inr_injective))
  obtain ⟨fc,eq⟩ := cutPair_roots ι ψ (Ω:=Ω) f J p q card D L V i (s:=roots L i) (t:=roots V i)
    ⟨fl,(compactFrobeniusRoots_eq ι ψ _ (fin:=fl)).symm⟩ ⟨fv,(compactFrobeniusRoots_eq ι ψ _ (fin:=fv)).symm⟩
  exact (compactFrobeniusRoots_eq ι ψ _ (fin:=fc)).trans eq

theorem compactFrobeniusRoots_zero (L : Sh ⥤ Sh) (z : IsZero L) (i : ℤ) : roots L i = 0 := by
  obtain ⟨fin,eq⟩ := cutZero_roots ι ψ (Ω:=Ω) f J p q card D L z i
  exact (compactFrobeniusRoots_eq ι ψ (act L i) (fin:=fin)).trans eq

end DimensionGrowth.Deligne
