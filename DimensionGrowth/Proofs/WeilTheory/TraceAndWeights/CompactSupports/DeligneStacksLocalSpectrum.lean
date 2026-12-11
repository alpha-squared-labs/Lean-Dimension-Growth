/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksOpenAmplitude

/-! Integer weights, geometric rank, and every Frobenius power for one
locally closed layer from its two ambient affine character groups. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k K Ω : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field K] [Fintype K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {X U Z : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] (J : CompactificationOf (Over.mk f))
    (p q : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K=p^q) (z : Z ⟶ X) [IsClosedImmersion z]
    (u : U ⟶ X) [IsOpenImmersion u] (comp : Set.range u.base = (Set.range z.base)ᶜ)
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (Integral k) X)
local notation "Λ" => Integral k
local notation "H" i:arg => compactSupportSheafCohomology (Λ) f J Ω i
local notation "φ" i:arg => compactSupportSheafFrobenius (Λ) f J Ω p q card i
local notation "O" => etaleModuleOpenPart (Λ) u
local notation "C" => etaleModuleClosedPart (Λ) z
local notation "sp" => stacksCharacterLimit ι ψ
local notation "sc" => stacksComplexCharacterLimit ι ψ

/-- Complex roots of this particular tower, always transported using the
original embedding from the coefficient field. -/
def stacksTowerRoots (i : ℤ) [Module.Finite Coeff ((sp).obj (D ⋙ (H i)))] : Multiset ℂ :=
  (((sp).map (Functor.whiskerLeft D (φ i))).hom.charpoly.map ι).roots

local notation "roots" T:arg i:arg => stacksTowerRoots ι ψ (Ω:=Ω) f J p q card T i

omit [IsAlgClosed Ω] [LocallyOfFiniteType f] [QuasiCompact f] in
theorem stacksTowerRoots_card (i : ℤ) [Module.Finite Coeff ((sp).obj (D ⋙ (H i)))] :
    (roots D i).card = Module.finrank Coeff ((sp).obj (D ⋙ (H i))) := by
  rw [stacksTowerRoots,IsAlgClosed.card_roots_eq_natDegree,Polynomial.natDegree_map_eq_of_injective ι.injective,LinearMap.charpoly_natDegree]

theorem stacksComplexTower_finite (T : ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) [Module.Finite Coeff ((sp).obj T)] :
    Module.Finite ℂ ((sc).obj T) := by
  let := ι.toAlgebra
  exact inferInstanceAs (Module.Finite ℂ (TensorProduct Coeff ℂ ((sp).obj T)))

omit [IsAlgClosed Ω] [LocallyOfFiniteType f] [QuasiCompact f] in
theorem stacksTowerRoots_eq_complex (i : ℤ) [Module.Finite Coeff ((sp).obj (D ⋙ (H i)))]
    [Module.Finite ℂ ((sc).obj (D ⋙ (H i)))] :
    (roots D i) = (((sc).map (Functor.whiskerLeft D (φ i))).hom.charpoly).roots := by
  let := ι.toAlgebra
  exact congrArg Polynomial.roots (((sp).map (Functor.whiskerLeft D (φ i))).hom.charpoly_baseChange ℂ).symm

omit [IsAlgClosed Ω] [LocallyOfFiniteType f] [QuasiCompact f] in
theorem stacksTowerRoots_negative (i : ℤ) (neg : i < 0) [Module.Finite Coeff ((sp).obj (D ⋙ (H i)))] :
    (roots D i) = 0 := by
  have van (n : ℕᵒᵖ) : IsZero (((D ⋙ (H i)).obj n) : ModuleCat.{1} (Λ)) :=
    stacksCompactSheaf_negative (Ω:=Ω) f J (D.obj n) i neg
  have zero : IsZero ((sp).obj (D ⋙ (H i))) :=
    (ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ)).map_isZero
      ((IsZero.iff_id_eq_zero _).2 (limit.hom_ext fun n ↦ (van n).eq_of_tgt _ _))
  have := ModuleCat.subsingleton_of_isZero zero
  exact Multiset.card_eq_zero.mp ((stacksTowerRoots_card ι ψ (Ω:=Ω) f J p q card D i).trans Module.finrank_zero_of_subsingleton)

omit [IsAlgClosed Ω] [LocallyOfFiniteType f] [QuasiCompact f] in
theorem stacksTowerWeights_of_naturalDegrees (Q : ℝ) [∀ i : ℤ, Module.Finite Coeff ((stacksCharacterLimit ι ψ).obj (D ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]
    (weights : ∀ i : ℕ, ∀ α ∈ roots D (i:ℤ), ∃ w : ℤ, w ≤ i ∧ ‖α‖ = Q^((w:ℝ)/2)) :
    ∀ i : ℤ, ∀ α ∈ roots D i, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = Q^((w:ℝ)/2) := by
  intro i
  by_cases pos : 0 ≤ i
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, i = m := ⟨i.toNat,by omega⟩
    exact weights m
  · rw [stacksTowerRoots_negative ι ψ (Ω:=Ω) f J p q card D i (lt_of_not_ge pos)]
    simp

variable (levelU : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite ((((D ⋙ etaleModuleOpenPart (Integral k) u) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k)))
  (levelX : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite (((D ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k)))
  (levelZ : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite ((((D ⋙ etaleModuleClosedPart (Integral k) z) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k)))
  [∀ i : ℤ, Module.Finite Coeff ((stacksCharacterLimit ι ψ).obj (D ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]
  [∀ i : ℤ, Module.Finite Coeff ((stacksCharacterLimit ι ψ).obj ((D ⋙ etaleModuleClosedPart (Integral k) z) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]

include comp levelU levelX levelZ in
theorem stacksOpenLayerSpectrum (d : ℕ) (dim : topologicalKrullDim X ≤ d) (Q : ℝ)
    (torsion : ∀ n, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj n) = 0)
    (wX : ∀ i : ℤ, ∀ α ∈ roots D i, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = Q^((w:ℝ)/2))
    (wZ : ∀ i : ℤ, ∀ α ∈ roots (D ⋙ (C)) i, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = Q^((w:ℝ)/2)) :
    ∃ s : ℕ → Multiset ℂ, (∀ i, (s i).card = Module.finrank Coeff ((sp).obj ((D ⋙ (O)) ⋙ (H (i:ℤ))))) ∧
      (∀ i, ∀ α ∈ s i, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = Q^((w:ℝ)/2)) ∧
      ∀ e : ℕ, (∑ i ∈ Finset.range (2*d+1), (-1:ℂ)^i * ((s i).map (·^e)).sum) =
        (∑ i ∈ Finset.range (2*d+1), (-1:ℂ)^i * ((roots D (i:ℤ)).map (·^e)).sum) -
        ∑ i ∈ Finset.range (2*d+1), (-1:ℂ)^i * ((roots (D ⋙ (C)) (i:ℤ)).map (·^e)).sum := by
  have fu (i : ℤ) : Module.Finite Coeff ((sp).obj ((D ⋙ (O)) ⋙ (H i))) :=
    stacksSignedOpen_finite ι ψ (Ω:=Ω) f J p q card z u comp D (i-1) i (by omega) (levelZ (i-1))
  have cu (i : ℤ) : Module.Finite ℂ ((sc).obj ((D ⋙ (O)) ⋙ (H i))) := stacksComplexTower_finite ι ψ _
  have cx (i : ℤ) : Module.Finite ℂ ((sc).obj (D ⋙ (H i))) := stacksComplexTower_finite ι ψ _
  have cz (i : ℤ) : Module.Finite ℂ ((sc).obj ((D ⋙ (C)) ⋙ (H i))) := stacksComplexTower_finite ι ψ _
  refine ⟨fun i ↦ roots (D ⋙ (O)) (i:ℤ),fun i ↦ stacksTowerRoots_card ..,?_,?_⟩
  · intro i α mem
    have src := stacksSignedOpen_root ι ψ (Ω:=Ω) f J p q card z u comp D (i-1) i (by omega) (levelZ (i-1)) (Polynomial.isRoot_of_mem_roots mem)
    rcases src with h|h
    · have hz : α ∈ roots (D ⋙ (C)) (i-1) := (Polynomial.mem_roots (Polynomial.map_ne_zero (LinearMap.charpoly_monic _).ne_zero)).mpr h
      obtain ⟨w,hw,hq⟩ := wZ _ _ hz
      exact ⟨w,by omega,hq⟩
    · exact wX _ _ ((Polynomial.mem_roots (Polynomial.map_ne_zero (LinearMap.charpoly_monic _).ne_zero)).mpr h)
  · intro e
    simp only [stacksTowerRoots_eq_complex]
    exact stacksBoundedSignedOpen_powerTrace ι ψ (Ω:=Ω) f J p q card z u comp D levelU levelX levelZ d dim torsion e

end DimensionGrowth.Deligne
