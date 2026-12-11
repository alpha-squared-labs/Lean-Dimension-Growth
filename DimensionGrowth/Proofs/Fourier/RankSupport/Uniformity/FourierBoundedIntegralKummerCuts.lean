/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralKummerCuts
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericJumpHypersurface

/-! One bounded dense principal cut works for the genuine quadratic compact
cohomology on every accepted cell of the full joint phase graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
open scoped Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev integralSignedGraphWeightIndex (p n : ℕ) := (1 : Fin 2).natAdd (p+n)
abbrev integralSignedGraphParameterIndex (p n : ℕ) (i : Fin p) := (i.castAdd n).castAdd 2

section Piece
variable {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
variable {q : ℕ} (h : Fin q → Fin (p+n+2))
local notation "T" => integralSignedCellRing s (p+n+2) a (integralSignedGraphWeightIndex p n)
local notation "π" => integralSignedCellProjection s a (integralSignedGraphWeightIndex p n) h
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (integralSignedGraphWeightIndex p n) (integralSignedGraphWeightIndex p n)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (integralSignedGraphWeightIndex p n)).1
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

def integralProjectedCellCompactification : CompactificationOf (Over.mk (π)) := by
  have : LocallyOfFinitePresentation (π) := integralSignedCellProjection_finitePresentation s a _ _
  exact (hasCompactification_of_compactSpace_quasiSeparatedSpace (π)).choose

/-- This is lissity of the actual compact cohomology of the pulled-back
integral Kummer line on every pullback of this cell over the given cut. -/
def integralProjectedCellKummerLisseOn (Λ : Type) [CommRing Λ] [Finite Λ] {K : Type} [Field K]
    (θ : IntegralPatternRing (p+n+2) b s →+* K) (P : PrimeSpectrum (Poly K q)) (d : Poly K q) : Prop :=
  ∀ (V : Scheme.{0}) [IsReduced V] (c : V ⟶ Spec (.of (Poly K q))),
    (∀ z : V,P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
    ∀ (Z : Scheme.{0}) (t : Z ⟶ Spec (.of (T))) (f : Z ⟶ V)
      (sq : IsPullback t f (π) (c ≫ sp (MvPolynomial.map (σ:=Fin q) θ))) (i : ℤ),
      IsFiniteTypeLocallyConstant Λ V.smallEtaleTopology
        (PhasePair.relativeCompactCohomology Λ f ((integralProjectedCellCompactification p n s a h).baseChange sq)
          ((etaleModuleInverseImage.{0,0} Λ t).obj (finiteKummerCoefficient (u) (et) Λ)) i)

abbrev integralSignedGraphCellCompactification :=
  integralProjectedCellCompactification p n s a (integralSignedGraphParameterIndex p n)

abbrev integralSignedGraphCellKummerLisseOn :=
  integralProjectedCellKummerLisseOn p n s a (integralSignedGraphParameterIndex p n)
end Piece

/-- The degree is chosen before the finite field, arities, phase, accepted
format and component. Every cohomological degree and every cell of the
same bounded joint graph use the same principal cut in the retained coordinates. The finite coefficient ring is fixed. -/
theorem boundedPhase_uniformKummerProjectionCut (b extra : ℕ)
    (coords : ∀ p n : ℕ,Fin (p+extra) → Fin (p+n+2)) (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (p n : ℕ) (A : Phase k p n), A.bounded b → ringChar k ≠ 2 →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val ((1 : Fin 2).natAdd (p+n))) θ) ∧
        ∀ P : PrimeSpectrum (Poly (Alg k) (p+extra)), ∃ d : Poly (Alg k) (p+extra),d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
          complexity {z | eval z d ≠ 0} ((p+extra)+(N+1)+1) ∧ ∀ a ∈ s.2,integralProjectedCellKummerLisseOn p n s a (coords p n) Λ θ P d := by
  classical
  let C := signedGraphFormatBudget b
  let I := Fin (b+1) × Fin (b+1) × ((s : IntegralPatternFormat C) × Finset (Fin s.1.val))
  choose M cuts using fun q : I ↦
    integralSignedCell_fieldUniformKummerCut q.2.2.1 q.2.2.2 (integralSignedGraphWeightIndex q.1 q.2.1) (coords q.1 q.2.1)
      Λ (integralProjectedCellCompactification q.1 q.2.1 q.2.2.1 q.2.2.2 (coords q.1 q.2.1))
  let N := Finset.univ.sup M
  refine ⟨2^(C*C)*N,?_⟩
  intro k _ p n A size odd
  obtain ⟨s,θ,parts⟩ := boundedPhase_integralSignedGraphCells A size odd
  refine ⟨s,θ,parts,fun P ↦ ?_⟩
  let Cell := {a // a ∈ s.2}
  have dim := size.1.1
  let index (a : Cell) : I := (⟨p,by omega⟩,⟨n,by omega⟩,⟨s,a.val⟩)
  choose d nonzero degrees _ localOn using fun a : Cell ↦ cuts (index a) (Alg k) θ P
  let whole : Poly (Alg k) (p+extra) := ∏ a : Cell,(d a : Poly (Alg k) (p+extra))
  have live : whole ∉ P.asIdeal := by
    intro bad
    obtain ⟨a,_,off⟩ := P.isPrime.prod_mem_iff.mp bad
    exact nonzero a off
  have count : Fintype.card Cell ≤ 2^(C*C) := by
    simpa [Cell,C] using (integralSignedCell_bounds s (p+n+2) ∅ (integralSignedGraphWeightIndex p n)).1
  have degree : whole.totalDegree ≤ 2^(C*C)*N := calc
    _ ≤ ∑ a : Cell,(d a : Poly (Alg k) (p+extra)).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _a : Cell,N := Finset.sum_le_sum (fun a _ ↦ (degrees a).trans (Finset.le_sup (f:=M) (Finset.mem_univ (index a))))
    _ = Fintype.card Cell*N := by simp
    _ ≤ 2^(C*C)*N := Nat.mul_le_mul_right _ count
  refine ⟨whole,live,degree,principalCut_complexity _ degree,?_⟩
  intro a ha V _ c on Z t f sq i
  apply localOn ⟨a,ha⟩ V c _ Z t f sq i
  intro z
  exact ⟨(on z).1,fun bad ↦ (on z).2 ((c z).isPrime.prod_mem_iff.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,bad⟩)⟩

/-- The degree is chosen before the finite field, arities, phase, accepted
format and component. Every cohomological degree and every cell of the
same bounded joint graph use the very same principal cut in the original
parameters. The finite coefficient ring is fixed. -/
theorem boundedPhase_uniformIntegralKummerCut (b : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (p n : ℕ) (A : Phase k p n), A.bounded b → ringChar k ≠ 2 →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val ((1 : Fin 2).natAdd (p+n))) θ) ∧
        ∀ P : PrimeSpectrum (Poly (Alg k) p), ∃ d : Poly (Alg k) p,d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
          complexity {z | eval z d ≠ 0} (p+(N+1)+1) ∧ ∀ a ∈ s.2,integralSignedGraphCellKummerLisseOn p n s a Λ θ P d := by
  exact boundedPhase_uniformKummerProjectionCut b 0 integralSignedGraphParameterIndex Λ

end DimensionGrowth.Fourier
