/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourZeroShiftRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows

/-! The opposite-scalar rows including all vertex displacements and the
single dual frequency surviving on the eight-variable quotient. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def planeBase_allOppositeTable : List (ℝ × ℕ) := (7,16)::oppositeRankTable 8 planeBase_oppositeCost

/-- The original one-third-scale inequality also holds on the full vertex. -/
theorem planeBase_originalOppositeThird {n : ℕ} (room : 8≤n) :
    ∀ a∈quotientFrequencyTable (n-8) planeBase_allOppositeTable,
      (1+(1:ℝ)/3)*a.1-(1/3)*a.2≤(n:ℝ)-3-1/3 := by
  intro a h
  rcases List.mem_cons.mp h with rfl | mem
  · norm_num; linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  have exps : 4*e.1-e.2≤14 := by
    rcases List.mem_cons.mp he with rfl|inTable
    · norm_num
    · exact planeBase_oppositeThird _ inTable
  simp only [Nat.cast_add,Nat.cast_sub room,Nat.cast_ofNat]
  linarith

/-- Completing the eight-variable opposite table at the single pair (0,0)
uses the exact Fourier transform of the constant zero-displacement kernel. -/
private theorem planeBase_includeOppositeZero {k : Type} [Field k] [Fintype k] {b : ℕ} (F : Poly k 8)
    (ψ : AddChar k ℂ) (nt : ψ≠1)
    (nonzero : rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (oppositeRankTable 8 planeBase_oppositeCost) b 2) :
    rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      planeBase_allOppositeTable (max 34 b) 2 := by
  obtain ⟨S,sets,cover⟩ := nonzero
  let extra : ℝ × ℕ := (7,16)
  let origin := ({0} : Set (Vec (Alg k) 16))
  let U (a : ℝ × ℕ) := if a=extra then origin else S a
  have disjoint {a : ℝ × ℕ} (old : a∈oppositeRankTable 8 planeBase_oppositeCost) : a≠extra := by
    rintro rfl
    rcases oppositeRankTable_mem old with no|⟨r,f,pos,cap,par,e⟩
    · norm_num [extra] at no
    · have exp := congrArg Prod.fst e
      have positive : (0:ℝ)<r := by exact_mod_cast pos
      cases f <;> norm_num [extra] at exp <;> linarith
  refine ⟨U,?_,?_⟩
  · intro a mem
    rcases List.mem_cons.mp mem with rfl|old
    · have originEq : origin = ((⊥ : Submodule (Alg k) (Vec (Alg k) 16)) : Set _) := by ext x; simp [origin]
      have accounted : complexity origin 34 := originEq ▸ quadricZeroCentre_linearSpace_complexity (⊥ : Submodule (Alg k) (Vec (Alg k) 16))
      have dim : codimAtLeast origin 16 := Or.inr ⟨le_rfl,affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))⟩
      simpa only [U,extra,ite_true] using And.intro (accounted.enlarge (le_max_left 34 b)) dim
    · simpa only [U,disjoint old,ite_false] using And.intro ((sets a old).1.enlarge (le_max_right 34 b)) (sets a old).2
  · intro z
    by_cases both : front (m:=8) (n:=8) z=0 ∧ back (m:=8) (n:=8) z=0
    · have zero : z=0 := by
        funext i
        cases i using Fin.addCases (m:=8) (n:=8) with
        | left i => exact congrFun both.1 i
        | right i => exact congrFun both.2 i
      have inside : extendVec (algebraMap k (Alg k)) z∈origin := by
        rw [zero];change extendVec _ 0=0;funext i;exact map_zero _
      refine ⟨extra,List.mem_cons_self,by simpa only [U,ite_true] using inside,?_⟩
      dsimp only
      rw [both.1,both.2,ExceptionalFour.oppositeZeroShift F ψ nt,ite_eq_left rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_natCast]
      let q := (Fintype.card k:ℝ)
      have qp : 0<q := by dsimp [q];positivity
      have one : 1≤q := by dsimp only [q];exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
      have small : q⁻¹^2≤q⁻¹ := by
        rw [pow_two]
        exact mul_le_of_le_one_right (inv_nonneg.mpr qp.le) (inv_le_one_of_one_le₀ one)
      change |q⁻¹-q⁻¹^2| *q^8≤2*q^(7:ℝ)
      rw [abs_of_nonneg (sub_nonneg.mpr small),show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast]
      calc _ ≤ q⁻¹*q^8 := mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
           _ = q^7 := by field_simp
           _ ≤ _ := by linarith [pow_nonneg qp.le 7]
    · obtain ⟨a,old,mem,cap⟩ := cover z
      refine ⟨a,List.mem_cons_of_mem _ old,by simpa only [U,disjoint old,ite_false] using mem,?_⟩
      by_cases head : front (m:=8) (n:=8) z=0
      · dsimp only
        have nz : back (m:=8) (n:=8) z≠0 := fun hz ↦ both ⟨head,hz⟩
        rw [head,ExceptionalFour.oppositeZeroShift F ψ nt,ite_eq_right nz,mul_zero,norm_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · simpa only [head,ite_false] using cap

/-- The genuine unmasked opposite-scalar Fourier transform on every
original displacement, including zero and all vertex directions. -/
theorem planeBase_allOriginalOppositeRows (gauss : Claim.quadraticAndScalarSums) (n : ℕ) : ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n) (ψ : AddChar k ℂ),3<ringChar k → geoForm 3 F → singularCodim F 3 →
    (geomNormal F 4 4 fun M ↦ containsPlane M.base) → ψ≠1 →
    rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (quotientFrequencyTable (n-8) planeBase_allOppositeTable) b 2 := by
  obtain ⟨c,eight⟩ := planeBase_effectiveOppositeRows gauss
  obtain ⟨b,lift⟩ := scalarPiece_quotientRows 8 n (max 34 c)
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo cod model nt
  obtain ⟨_,G,L,onto,eq,geoG,modelG⟩ := planeBase_residueQuotient F char geo model
  have base := planeBase_includeOppositeZero G ψ nt (eight k G ψ char geoG ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod) modelG nt)
  rw [eq]
  simpa only [Set.preimage_univ] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) base

end DimensionGrowth
