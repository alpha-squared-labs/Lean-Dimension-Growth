/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilLiftCompact
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzBinaryCharacterReduction

/-! Uniform top compact vanishing over the actual finite coefficient
rings of the character twist in Katz, Corollary 14. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n r : ℕ}

/-- All nontrivial linear twists over binary-power coefficient rings
with finite field quotient modulo two have vanishing top compact group. -/
@[expose] def finiteTopVanishes (P : ProjectivePencil k n r) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] [NeZero (2 : K)]
    (R : Type) [CommRing R] [Algebra ℤ_[2] R] [Ideal.IsMaximal (Ideal.span ({(2:R)} : Set R))]
    [Finite (R ⧸ Ideal.span ({(2:R)} : Set R))] (i level a : ℕ), (2:R)^a = 0 →
    ∀ (θ : AddChar k R), θ ≠ 1 →
    let f := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) R 2).obj
      ((arithmeticPullback f (ModuleCat.{0} R)).obj (P.finiteTwistedSheaf i level R θ)))

theorem residualTopVanishes.finite {P : ProjectivePencil k n r} (h : P.residualTopVanishes) :
    P.finiteTopVanishes := by
  intro K _ _ _ _ R _ _ _ _ i level a ann θ nt
  let p := ringChar k
  have prime := (FiniteField.card k p).choose_spec.1
  have diff : p ≠ 2 := by
    intro he
    have hk := CharP.cast_eq_zero k p
    rw [he] at hk
    exact NeZero.ne (2:K) (by simpa only [map_natCast,Nat.cast_ofNat,map_ofNat,map_zero] using congrArg (algebraMap k K) hk)
  have red := binaryResidueCharacter_ne_one p ((Nat.coprime_primes prime Nat.prime_two).mpr diff)
    (fun z : k ↦ by rw [nsmul_eq_mul,CharP.cast_eq_zero k p,zero_mul]) a ann θ nt
  exact h.finiteTwistedLine P K i level a ann θ red

/-- One cutoff suffices for all quadric–cubic pencils and every
finite level of every binary character lift with finite residue field. -/
theorem quadricCubic_finiteTwistedLine_uniform (n : ℕ) :
    ∃ cutoff : ℕ, ∀ (k : Type) [Field k] [Fintype k], cutoff < ringChar k →
      ∀ (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3),
        (quadricCubic Q F v hq hf).finiteTopVanishes := by
  obtain ⟨N,h⟩ := quadricCubic_twistedLineCompactTwo_uniform n
  exact ⟨N,fun k _ _ p Q F v hq hf ↦ (h k p Q F v hq hf).finite⟩

end DimensionGrowth.Katz.ProjectivePencil
