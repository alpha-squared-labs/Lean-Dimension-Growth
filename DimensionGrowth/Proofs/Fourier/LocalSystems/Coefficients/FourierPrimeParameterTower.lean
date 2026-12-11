/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterReduction

/-! Over a fixed odd prime field the original character over any finite
extension specializes one prime-field family. The comparison uses a
single multiplier and intertwines all reductions of the original order. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem change_source_eq {k A R T : Type} [Field k] [Fintype k] [CommRing A]
    [Algebra k A] [CommRing R] [CommRing T] (r : A) (et : Algebra.Etale A (Cover k r))
    (f : R →+* T) (ψ ψ' : AddChar k R) (χ χ' : AddChar k T) (a : ψ = ψ') (b : χ = χ')
    (c : ∀ z, f (ψ z) = χ z) (d : ∀ z, f (ψ' z) = χ' z) :
    eqToHom (congrArg (characterSheaf r et) a) ≫ changeCharacterSheaf f r et ψ' χ' d =
      changeCharacterSheaf f r et ψ χ c ≫
        (sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.restrictScalars.{0} f)).map
          (eqToHom (congrArg (characterSheaf r et) b)) := by
  subst ψ'; subst χ'; simp

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [Algebra (ZMod p) k]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "θₚ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
local notation "θ" n:arg => originalOrderCharacter ι (θₚ) n
local notation "q" n:arg => binaryOrderLevelCongr (characterOrder_eq_primeOrder (p:=p) ι ψ nt) n
local notation "χ" n:arg => ((q n).toMonoidHom.compAddChar (originalOrderCharacter ι ψ n))
local notation "red" le:arg => originalOrderReduce ι (θₚ) le

theorem extensionOrderCharacter_reduce {m n : ℕ} (le : m ≤ n) (x : k) :
    (red le) ((χ n) x) = (χ m) x := by
  change (red le) ((q n) _) = (q m) _
  rw [← binaryOrderLevelCongr_reduce (characterOrder_eq_primeOrder (p:=p) ι ψ nt) le]
  exact congrArg (q m) (originalOrderCharacter_reduce ι ψ le x)

/-- At all precisions the actual sheaf over the extension is identified,
on the same affine base, with the prime-field sheaf of the scaled phase.
The displayed square includes arbitrary reductions between positive levels. -/
theorem originalSheaf_primeFieldParameterTower (odd : p ≠ 2) :
    ∃ a : kˣ, ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra (ZMod p) A]
      [IsScalarTower (ZMod p) k A] (r : A),
      let s := algebraMap k A (a:k)*r
      let e := (finiteEtale_fibre k A r).1
      let d := (finiteEtale_fibre (ZMod p) A s).1
      ∃ iso : ∀ n : ℕ, characterSheaf r e (χ n) ≅ characterSheaf s d (θ n),
        ∀ {m n : ℕ} (le : m ≤ n),
          (iso n).hom ≫ changeCharacterSheaf (red le) s d (θ n) (θ m) (originalOrderCharacter_reduce ι (θₚ) le) =
            changeCharacterSheaf (red le) r e (χ n) (χ m) (extensionOrderCharacter_reduce (p:=p) ι ψ nt le) ≫
              (sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.restrictScalars.{0} (red le))).map (iso m).hom := by
  obtain ⟨h,nh,fac⟩ := originalOrder_primeTrace (p:=p) ι ψ nt
  let a := Units.mk0 h nh
  refine ⟨a,fun A _ _ _ _ _ r ↦ ?_⟩
  let tr := (Algebra.trace (ZMod p) k).toAddMonoidHom
  let ξ (n : ℕ) := ((θ n).compAddMonoidHom tr).mulShift (a:k)
  let e := (finiteEtale_fibre k A r).1
  have eq (n : ℕ) : χ n = ξ n := DFunLike.ext _ _ fun z ↦ fac n z
  have oddp : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; exact odd
  have invert (n : ℕ) : IsIso (primeTraceDilationMap r a (θ n)) := by
    apply primeTraceDilationMap_isIso
    simpa only [map_natCast] using (traceKernel_level_isUnit (k:=ZMod p) (L:=k) (n+1) oddp).map (orderLevelMap ι (θₚ) (n+1))
  let iso (n : ℕ) := eqToIso (congrArg (characterSheaf r e) (eq n)) ≪≫ asIso (primeTraceDilationMap r a (θ n))
  refine ⟨iso,fun {m n} le ↦ ?_⟩
  let S := sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.restrictScalars.{0} (red le))
  have nat := primeTraceDilationMap_change r a (θ n) (θ m) (red le) (originalOrderCharacter_reduce ι (θₚ) le)
  have src := change_source_eq r e (red le) (χ n) (ξ n) (χ m) (ξ m) (eq n) (eq m)
    (extensionOrderCharacter_reduce (p:=p) ι ψ nt le) (fun z ↦ originalOrderCharacter_reduce ι (θₚ) le (tr ((a:k)*z)))
  change (eqToHom (congrArg (characterSheaf r e) (eq n)) ≫ primeTraceDilationMap r a (θ n)) ≫ _ = _ ≫ S.map (eqToHom (congrArg (characterSheaf r e) (eq m)) ≫ primeTraceDilationMap r a (θ m))
  rw [Category.assoc,nat,← Category.assoc,src,Category.assoc,S.map_comp]

end DimensionGrowth.Fourier
