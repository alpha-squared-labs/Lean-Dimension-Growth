/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleAdicPhase

/-! Boundary excision for the original compact groups with their coefficient
action. An objectwise isomorphism on the union of the marked open charts
already respects the common integral group ring. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R K : Type} [CommRing R] [Field K] [IsSepClosed K]
local notation "M" => ModuleCat.{0} R

/-- Lower dimensional boundary excision is an isomorphism of modules over
the full coefficient ring, computed by the usual localization morphism. -/
def fourierCompactModule_exciseLowerDimension {U V C X : Scheme.{0}}
    (u : U ⟶ V) [IsOpenImmersion u] (j : V ⟶ X) [IsOpenImmersion j]
    (i : C ⟶ V) [IsClosedImmersion i] (f : X ⟶ Spec (.of K)) [IsProper f]
    (outside : (Set.range u)ᶜ ⊆ Set.range i) (e : ℕ) (dim : topologicalKrullDim C ≤ e)
    (bound : FourierFiniteTypeDimensionBound K e) (F : Sheaf V.smallEtaleTopology M)
    (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0) (q : ℕ) (high : 2*e < q) :
    (fourierCompactModuleFunctor j R (q+1)).obj F ≅
      (fourierCompactModuleFunctor (u ≫ j) R (q+1)).obj ((arithmeticPullback u M).obj F) := by
  let h := i ≫ j
  let W := h.image
  let π := h.imageι ≫ f
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherian W := {}
  have cd := bound W π ((compactBoundaryClosure_dimension i j f).trans_le dim)
  rw [EtaleNearbyCycles.geometricField_cohomologicalDimension K,add_zero] at cd
  have cover (x : V) (hx : x ∉ Set.range u) : j x ∈ Set.range h.imageι := by
    obtain ⟨z,rfl⟩ := outside hx
    exact ⟨h.toImage z,congrArg (fun (a : C ⟶ X) ↦ a z) h.toImage_imageι⟩
  let L := openLocalization (u ≫ j) ((extensionByZero j R).obj F)
  let H := fourierModuleCohomologyFunctor X R (q+1)
  let v := H.map L.f
  have bij : Function.Bijective v :=
    interiorBoundary_localizationBijective u j h.imageι cover F N pos ann (2*e) q cd high
  let linear := (LinearEquiv.ofBijective v.hom bij).toModuleIso
  exact linear.symm ≪≫ (fourierCompactModuleFunctor (u ≫ j) R (q+1)).mapIso (sharedOpen_restrictExtension u j F)

variable {k : Type} [Field k] [Fintype k] {n e N : ℕ} {S : Set (Vec (Alg k) n)}
    (dim : affineDim S = ↑(e+1)) {P : Poly (Alg k) n}
local notation "I" => {C | topComponent S C (e+1)}
local notation "V" => Spec (.of (fourierComponentRing S))

/-- On the whole original fibre, annihilated coefficient sheaves which
agree on the union of the marked charts have isomorphic compact top
cohomology as modules, before specializing or passing to the inverse limit. -/
theorem fourierCompactModule_compareOnMarkedUnion
    (y : I → Fin (e+1) → Poly (Alg k) n) (t : I → Fin (e+1)) (g : I → Poly (Alg k) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    {X : Scheme.{0}} (j : (V) ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of (Alg k))) [IsProper f]
    (bound : FourierFiniteTypeDimensionBound (Alg k) e) (G F : Sheaf (V).smallEtaleTopology M)
    (agrees : let o := Sigma.desc (fun C : I ↦ fourierChartInClosure dim C (y C) (g C))
      Nonempty ((arithmeticPullback o M).obj G ≅ (arithmeticPullback o M).obj F))
    (m : ℕ) (pos : 0 < m) (annG : m • 𝟙 G = 0) (annF : m • 𝟙 F = 0) :
    Nonempty ((fourierCompactModuleFunctor j R (2*(e+1))).obj G ≅
      (fourierCompactModuleFunctor j R (2*(e+1))).obj F) := by
  let v (C : I) := fourierChartInClosure dim C (y C) (g C)
  have : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  let o := Sigma.desc v
  have : IsOpenImmersion o := isOpenImmersion_sigmaDesc _ v (fourierChartInClosure_disjoint dim y t g charts)
  obtain ⟨O,Z,i,closed,complement,dimension,union⟩ := (fourierPhaseCharts_closedBoundary dim y t g charts).openUnion
  have outside : (Set.range o)ᶜ ⊆ Set.range i := by
    rw [complement]
    apply Set.compl_subset_compl.mpr
    rw [union]
    rintro x hx
    obtain ⟨C,a,rfl⟩ := Set.mem_iUnion.mp hx
    let U := fun A : I ↦ (Arrow.mk (v A)).left
    exact ⟨Sigma.ι U C a,congrArg (fun (z : U C ⟶ (V)) ↦ z a) (Sigma.ι_comp_desc v C)⟩
  let cmp (L : Sheaf (V).smallEtaleTopology M) (ann : m • 𝟙 L = 0) :=
    fourierCompactModule_exciseLowerDimension o j i f outside e dimension bound L m pos ann (2*e+1) (by omega)
  rw [show 2*(e+1) = (2*e+1)+1 by omega]
  exact ⟨cmp G annG ≪≫ (fourierCompactModuleFunctor (o ≫ j) R _).mapIso agrees.some ≪≫ (cmp F annF).symm⟩

end DimensionGrowth
