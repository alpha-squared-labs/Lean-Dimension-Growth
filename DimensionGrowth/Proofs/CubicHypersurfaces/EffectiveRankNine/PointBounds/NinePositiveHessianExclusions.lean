/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveEffectiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian

/-! Explicit restrictions on each transverse flag in the remaining
nine-variable residue table. The Hessian pencils and the binary
polarization work over the geometric residue field itself. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- In the effective nine-space, a flag of rank R has a radical
of dimension 6-R. A nonsingular single binary output can occur only
at R at most five. At R=5 some radical polar is not proportional
to the square of the defining equation of the same hyperplane. -/
def nineBinaryRankRestrictions {k : Type} [Field k] (G : Poly k 9) (A S H : Submodule k (Vec k 9)) (R : ℕ) : Prop :=
  finrank k A+R=6 ∧ ((∃ E,oneBinaryOutput G E S H) →
    R≤5 ∧ (R=5 → ∀ l : Vec k 9 →ₗ[k] k,H=l.ker → ∃ a∈A,∀ c : k,∃ x : Vec k 9,eval x (polar G a)≠c*(l x)^2))

/-- These restrictions follow from the actual nine-variable residual
alternative over every infinite field of characteristic other than two. -/
theorem nineBinaryRankRestrictions_of_residual {k : Type} [Field k] [Infinite k] [NeZero (2:k)]
    {G : Poly k 9} (hom : G.IsHomogeneous 3) (full : effective G=9) {A S H : Submodule k (Vec k 9)} {R : ℕ}
    (flag : normalFlag G A S H R) (width : finrank k S+3=9)
    (residual : (∀ y : Vec k 9,(hessian G y).rank<9) ∨ ¬hasOneBinaryOutput G H) :
    nineBinaryRankRestrictions G A S H R := by
  have rad : finrank k A+R=finrank k S := by obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := flag; exact eq
  refine ⟨by omega,?_⟩
  rintro ⟨E,binary⟩
  have impossible (large : ∃ y : Vec k 9,9≤(hessian G y).rank) : False := by
    rcases residual with small|denied
    · obtain ⟨y,hy⟩ := large
      exact (small y).not_ge hy
    · exact denied ⟨E,S,binary,width⟩
  constructor
  · by_contra! high
    obtain ⟨y,ry⟩ := oneBinaryOutput_hessianRank_atLeast hom flag (by omega) binary
    exact impossible ⟨y,by omega⟩
  · rintro rfl l hyper
    by_contra! squares
    exact impossible (nineVariable_rankFiveHessian_of_radicalSquares hom full flag width binary l hyper squares)

/-- The remaining table with a particular positive flag supplied.
The geometric output may have any number of independent binary
coordinates. Only flags satisfying the proven rank restrictions
enter this formulation. -/
def ninePositiveRowsOnRestrictedFlags : Prop :=
  ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
    (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
    ¬hasSingularLinearSpace (geometric F) 5 →
    ((∀ y : Vec (Alg k) 9,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
    ∀ (A S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
    finrank (Alg k) S+3=9 → 3≤R →
    (∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    nineBinaryRankRestrictions (geometric F) A S (baseSpace H) R →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

/-- The finite-field table is equivalent to proving it on the
specified restricted flags. For a residual rank-six flag every single
nonsingular output is excluded. For rank five its remaining radical
cannot have only squares of the normal. -/
theorem ninePositiveRowsIn_iff_restrictedFlags : ninePositiveRowsIn 9 ↔ ninePositiveRowsOnRestrictedFlags := by
  constructor
  · rintro ⟨C,b,p,table⟩
    refine ⟨C,b,p,?_⟩
    intro k _ _ F H ψ char nontriv geo full cod components noPlane residual A S R flag width large active _
    exact table k F H ψ char nontriv geo full cod ⟨A,S,R,flag,width,large,active⟩ components noPlane residual
  · rintro ⟨C,b,p,table⟩
    refine ⟨C,b,max p 2,?_⟩
    intro k _ _ F H ψ char nontriv geo full cod positive components noPlane residual
    obtain ⟨A,S,R,flag,width,large,active⟩ := positive
    have high : 2<ringChar (Alg k) := ((le_max_right ..).trans_lt char).trans_eq (Algebra.ringChar_eq k (Alg k))
    let : NeZero (2:Alg k) := ⟨fun zero ↦ high.not_ge (Nat.le_of_dvd (by decide : 0<2)
      ((ringChar.spec (Alg k) 2).mp (by simpa using zero)))⟩
    have ranks := nineBinaryRankRestrictions_of_residual (geo.1.map _) ((effective_baseChange (E:=Alg k) F).trans full)
      flag width residual
    exact table k F H ψ ((le_max_left ..).trans_lt char) nontriv geo full cod components noPlane residual A S R
      flag width large active ranks

end DimensionGrowth
