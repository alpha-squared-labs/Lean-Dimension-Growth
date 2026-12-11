/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialLocal
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteCharacterVanishing
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The finite-coefficient curve formula with nonzero wild conductor.
On the affine line the nontrivial additive character of the coordinate has
zero compact cohomology, and the same character on the geometric generic
field has a single upper break of one on its cyclic quotient at infinity. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module Polynomial MeasureTheory
open scoped Classical ENNReal WithZero
namespace DimensionGrowth.Fourier
open ArtinSchreierInfinity ArtinSchreierTwist KloostermanPolynomialCover EtaleCompactSections
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem characterLine_fixedCodim {S G : Type*} [Field S] [Group G] (χ : G →* Sˣ) (H : Subgroup G) :
    inertiaFixedCodim (characterLine χ) H = if H ≤ χ.ker then 0 else 1 := by
  classical
  by_cases trivial : H ≤ χ.ker
  · have fixed : Representation.invariants ((characterLine χ).comp H.subtype) = ⊤ := by
      apply top_unique
      intro x _ g
      change (χ (g : G) : S) * x = x
      rw [show χ (g : G) = 1 from trivial g.property,Units.val_one,one_mul]
    rw [inertiaFixedCodim,fixed,finrank_top,Nat.sub_self,ite_eq_left trivial]
  · have fixed : Representation.invariants ((characterLine χ).comp H.subtype) = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      change x = 0
      by_contra nx
      apply trivial
      intro g hg
      have eq : (χ g : S) * x = x := hx ⟨g,hg⟩
      exact Units.ext (mul_right_cancel₀ nx (eq.trans (one_mul x).symm))
    rw [inertiaFixedCodim,fixed,finrank_bot S S,finrank_self S,Nat.sub_zero,ite_eq_right trivial]

/-- A representation and an equivalent inflation have the same fixed
codimension at a subgroup and its image in the quotient. -/
theorem inertiaFixedCodim_quotient {S G H V W : Type*} [Field S] [Group G] [Group H]
    [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]
    {ρ : Representation S G V} (τ : Representation S H W) (f : G →* H)
    (e : ρ.Equiv (τ.comp f)) (I : Subgroup G) :
    inertiaFixedCodim ρ I = inertiaFixedCodim τ (I.map f) := by
  let A := Representation.invariants (ρ.comp I.subtype)
  let B := Representation.invariants (τ.comp (I.map f).subtype)
  have same : A = B.comap e.toLinearEquiv.toLinearMap := by
    ext v
    change (∀ g : I, ρ (g : G) v = v) ↔ ∀ h : I.map f, τ (h : H) (e v) = e v
    have comm (g : G) : e (ρ g v) = τ (f g) (e v) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
    constructor
    · rintro fixed ⟨h,g,hg,rfl⟩
      exact (comm g).symm.trans (congrArg e (fixed ⟨g,hg⟩))
    · intro fixed g
      exact e.injective ((comm g).trans (fixed ⟨f g,⟨g,g.property,rfl⟩⟩))
  let u : A ≃ₗ[S] B := (LinearEquiv.ofEq _ _ same).trans (e.toLinearEquiv.ofSubmodule' B)
  exact congrArg₂ Nat.sub e.toLinearEquiv.finrank_eq u.finrank_eq

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Swan integral on the finite Galois quotient carrying a representation. -/
def quotientUpperSwan (F : Type*) [Field F] [Algebra F L] (w : Valuation L ℤᵐ⁰)
    {S V : Type*} [Field S] [AddCommGroup V] [Module S V] (ρ : Representation S (Gal(L/F)) V) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t ↦ (inertiaFixedCodim ρ (upperGroup F w t) : ℝ≥0∞)) u

theorem quotientUpperSwan_singleBreak {S : Type*} [Field S] (w : Valuation L ℤᵐ⁰)
    (χ : Gal(L/F) →* Sˣ) (nt : χ ≠ 1) (m : ℕ)
    (groups : ∀ u : ℝ, upperGroup F w u = if u ≤ m then ⊤ else ⊥) :
    quotientUpperSwan F w (characterLine χ) = m := by
  classical
  have top : ¬ (⊤ : Subgroup (Gal(L/F))) ≤ χ.ker :=
    fun ker ↦ nt (MonoidHom.ext fun g ↦ ker (Subgroup.mem_top g))
  unfold quotientUpperSwan
  calc
    _ = ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) m).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
      apply lintegral_congr
      intro t
      by_cases pos : 0 < t <;> by_cases low : t ≤ m <;>
        simp [Set.mem_Ioc,Set.mem_Ioi,groups,characterLine_fixedCodim,pos,low,top]
    _ = _ := by rw [lintegral_indicator_const measurableSet_Ioc,Real.volume_Ioc]; simp

variable (K k : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
  [Field k] [Fintype k] [Algebra k K]
variable {S : Type} [Field S] [Finite S] [CharP S 2]
local notation "F₀" => RatFunc K
local notation "Ω" => SeparableClosure (F₀)
local notation "j" => (parameterCompactification K (1 : K[X])).j
local notation "A" => Localization.Away (1 : K[X])
local instance : IsDomain (A) := Localization.Away.isDomain one_ne_zero
local notation "t" => algebraMap K[X] (A) Polynomial.X
local notation "et" => (finiteEtale_fibre k (A) (t)).1

def affineCharacterCompactRank (ψ : AddChar k S) (i : ℕ) : ℕ :=
  finrank S ((fourierCompactModuleFunctor (j) S i).obj (characterSheaf (t) (et) ψ))

omit [NeZero (2 : K)] in
theorem affineLine_puncture_count : Nat.card (punctures K (j)) = 1 := by
  let e := Equiv.ofBijective _ (boundaryOfRoot_bijective K (1 : K[X]) one_ne_zero)
  change Nat.card {x : binaryProjectiveLine K // x ∉ Set.range (j)} = 1
  rw [← Nat.card_congr e,Finite.card_option]
  simp

/-- A wild rank-one example of GOS. The valuation, character and finite
quotient refer to the same Artin–Schreier cover as the compact groups. -/
theorem affineCharacterEuler (ψ : AddChar k S) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) :
    ∃ (z : Ω) (root : z ^ Fintype.card k - z = algebraMap (F₀) (Ω) RatFunc.X)
      (L : IntermediateField (F₀) (Ω)) (normal : Normal (F₀) L) (χ : Gal(L/(F₀)) →* Sˣ)
      (w : Valuation L ℤᵐ⁰), χ ≠ 1 ∧
      character ψ root = χ.comp (restriction L normal) ∧ (w.comap (algebraMap (F₀) L)).IsEquiv (infinity K) ∧
      quotientUpperSwan (F₀) w (characterLine χ) = 1 ∧
      (affineCharacterCompactRank K k ψ 0 : ℝ) - affineCharacterCompactRank K k ψ 1 + affineCharacterCompactRank K k ψ 2 =
        (2 - Nat.card (punctures K (j))) - (quotientUpperSwan (F₀) w (characterLine χ)).toReal := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  obtain ⟨z,root⟩ := exists_root k (Ω) (algebraMap (F₀) _ RatFunc.X)
  obtain ⟨L,normal,χ,nχ,_,factor,_,w,_,above,_,groups,_⟩ :=
    polynomial_character_pole (p := p) ψ nt (Polynomial.X : K[X]) (by simp) (by simp) (z := z) root
  have swan : quotientUpperSwan (F₀) w (characterLine χ) = 1 := by
    simpa using quotientUpperSwan_singleBreak w χ nχ 1 (by simpa using groups)
  have zero (d : ℕ) : affineCharacterCompactRank K k ψ d = 0 := by
    let : Subsingleton ((fourierCompactModuleFunctor (j) S d).obj (characterSheaf (t) (et) ψ)) :=
      EndpointOrthogonality.affineFiniteCharacter_vanish K k ψ odd nt d
    exact finrank_zero_of_subsingleton
  refine ⟨z,root,L,normal,χ,w,nχ,factor,above,swan,?_⟩
  rw [swan,affineLine_puncture_count,zero,zero,zero]
  norm_num

end DimensionGrowth.Fourier
