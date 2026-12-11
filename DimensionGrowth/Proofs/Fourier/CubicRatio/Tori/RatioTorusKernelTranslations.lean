/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusKappaCoinvariants
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! On each of the two actual ratio curves every translation of the
Artin–Schreier cover occurs in the kernel of projection to the torus.
Consequently the twist has zero coinvariants over finite coefficient
rings as soon as its character sum is zero and the field size is a unit. -/
public noncomputable section
open CategoryTheory CommAlgCat Polynomial
namespace DimensionGrowth
open ArtinSchreierTwist
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [Algebra k (LaurentPolynomial K)]
    (U κ : K) (c : Bool) [IsDomain (ratioTorusSource U c)]
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "E" => FractionRing (S)
local notation "Ω" => AlgebraicClosure (E)
local notation "π" => finiteEtale_fiberMap (R) (S) (Ω)
local notation "ρ" => AdjoinRoot.root (X ^ 2 - (X - C (ratioTorusCoefficient U c)))
local notation "r" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * (ρ)
local notation "o" => affinePhaseLift k (Ω) (r)
local notation "t" => affinePhaseTranslation k (Ω) (r) (o)

include p in
/-- The kernel on the actual geometric fibre groups realizes every phase
translation, including all prime-field directions when k is not prime. -/
theorem ratioTorus_kernelTranslations (u : U ≠ 0) (odd : (2:K) ≠ 0) (nz : κ ≠ 0) (a : k) :
    ∃ g ∈ (π).ker, (t) g = Multiplicative.ofAdd a := by
  classical
  let H := ((π).ker.map (t)).toAddSubgroup'
  change a ∈ H
  by_contra outside
  let q := QuotientAddGroup.mk' H
  have nonzero : q a ≠ 0 := fun eq ↦ outside ((QuotientAddGroup.eq_zero_iff _).mp eq)
  obtain ⟨χ,ha⟩ := AddChar.exists_apply_ne_zero.mpr nonzero
  let ψ := χ.compAddMonoidHom q
  have nt : ψ ≠ 1 := fun eq ↦ ha (congrArg (fun h : AddChar k ℂ ↦ h a) eq)
  let θ := affinePhaseCharacter k (Ω) (r) (o) ψ
  have ker : (π).ker ≤ θ.ker := by
    intro g hg
    have mem : ((t) g).toAdd ∈ H := ⟨g,hg,rfl⟩
    have zero : q ((t) g).toAdd = 0 := (QuotientAddGroup.eq_zero_iff _).mpr mem
    apply Units.ext
    change ψ (-((t) g).toAdd) = 1
    change χ (q (-((t) g).toAdd)) = 1
    rw [map_neg,zero,neg_zero,χ.map_zero_eq_one]
  have onto := ratioTorus_geometricFundamentalGroup_surjective U u odd c (E) (Ω)
  let descended := (π).liftOfSurjective onto ⟨θ,ker⟩
  have comp : descended.comp (π) = θ := (π).liftOfRightInverse_comp _ _ _
  have : CharP K p := ratioTorus_constantField_charP (K:=K) k p
  have np : p ≠ 2 := by
    rintro rfl
    exact odd (by simpa using CharP.cast_eq_zero K 2)
  have gt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm np)
  obtain ⟨g,moved⟩ := ratioTorus_affinePhaseCharacter_moved U c (r) (o) ψ nt
    (ratioTorusFraction_deckMultiples_irreducible (k:=k) U c gt u (-κ) (neg_ne_zero.mpr nz))
  apply moved
  change θ _ = θ _
  rw [← comp]
  exact ratioTorus_descendedCharacter_deck U c descended g

/-- If every scalar phase value occurs on the entire module, averaging
over those scalars kills the coinvariants over any coefficient ring. -/
theorem coinvariants_of_characterScalars {A V G : Type*} [CommRing A] [AddCommGroup V] [Module A V] [Group G]
    (ψ : AddChar k A) (sum : ∑ a : k, ψ a = 0) (unit : IsUnit (Fintype.card k : A)) (T : Representation A G V)
    (scalars : ∀ a : k, ∃ g : G, ∀ v, T g v = ψ a • v) : Subsingleton T.Coinvariants := by
  suffices all : ∀ x : T.Coinvariants, x = 0 from ⟨fun x y ↦ (all x).trans (all y).symm⟩
  intro x
  obtain ⟨v,rfl⟩ := Representation.Coinvariants.mk_surjective T x
  let z := Representation.Coinvariants.mk T v
  have fixed (a : k) : ψ a • z = z := by
    obtain ⟨g,act⟩ := scalars a
    have h := Representation.Coinvariants.mk_self_apply T g v
    rwa [act,map_smul] at h
  have zero : (Fintype.card k : A) • z = 0 := by
    calc
      (Fintype.card k : A) • z = ∑ _ : k, z := by simp [Nat.cast_smul_eq_nsmul]
      _ = ∑ a : k, ψ a • z := Finset.sum_congr rfl (fun a _ ↦ (fixed a).symm)
      _ = 0 := by rw [← Finset.sum_smul,sum,zero_smul]
  exact unit.smul_left_cancel.mp (by simpa only [smul_zero] using zero)

include p in
/-- Coinvariants vanish for arbitrary modules over the finite character
rings of the original tower. Freeness of the torus stalk is unnecessary. -/
theorem ratioTorus_finiteRingCoinvariants (u : U ≠ 0) (odd : (2:K) ≠ 0) (nz : κ ≠ 0)
    {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] (ψ : AddChar k A)
    (sum : ∑ a : k, ψ a = 0) (unit : IsUnit (Fintype.card k : A))
    (M : Representation A (Aut (FiniteEtale.fiber.{0} (R) (Ω))) V)
    (T : Representation A (Aut (FiniteEtale.fiber.{0} (S) (Ω))) V)
    (twist : ∀ g v, T g v = (affinePhaseCharacter k (Ω) (r) (o) ψ g : A) • M ((π) g) v) :
    Subsingleton T.Coinvariants := by
  apply coinvariants_of_characterScalars ψ sum unit
  intro a
  obtain ⟨g,hg,tr⟩ := ratioTorus_kernelTranslations (p:=p) U κ c u odd nz (-a)
  have hπ : (π) g = 1 := hg
  have hχ : (affinePhaseCharacter k (Ω) (r) (o) ψ g : A) = ψ a := by
    change ψ (-((t) g).toAdd) = ψ a
    rw [tr]
    simp
  exact ⟨g,fun v ↦ by rw [twist,hπ,map_one,one_apply_eq_self,hχ]⟩

end DimensionGrowth
