/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourOppositeRows
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePhysicalKernel
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows

/-! The opposite-scalar kernel at a vertex displacement is constant in the
physical variable. Its single surviving dual frequency satisfies the same
quarter-scale exponent test as the nonvertex rows. -/
public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.ExceptionalFour

/-- Exact zero-shift transform over the original residue field. -/
theorem oppositeZeroShift {k : Type} [Field k] [Fintype k] {n : ℕ} (F : Poly k n)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (l : Vec k n) :
    scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 0 l =
      (((Fintype.card k:ℝ)⁻¹-(Fintype.card k:ℝ)⁻¹^2:ℝ):ℂ)*
        (if l=0 then (Fintype.card k:ℂ)^n else 0) := by
  rw [scalarPiece_opposite_physical ψ nt,singleFT]
  simp only [appendMask,Set.mem_univ,and_self,ite_true,oppositePhysicalKernel,add_zero]
  rw [←Finset.mul_sum,sum_char_dot ψ nt]

@[expose] def allOppositeTable : List (ℝ × ℕ) := (7,16)::oppositeRankTable 8 eightVariableOppositeCost

theorem allOpposite_quarter : ∀ a∈allOppositeTable,5*a.1-a.2≤19 := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl|mem
  · norm_num
  · exact eightVariableOpposite_quarter _ mem

private theorem eightAllRows : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8) (ψ : AddChar k ℂ),
    3<ringChar k → geoForm 3 F → singularCodim F 3 → exceptionalFour (geometric F) → ψ≠1 →
    rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      allOppositeTable b 2 := by
  obtain ⟨b,ordinary⟩ := unmaskedOppositeRows
  refine ⟨max 34 b,?_⟩
  intro k _ _ F ψ char geo cod model nt
  obtain ⟨S,sets,cover⟩ := ordinary k F ψ char geo.1 cod model nt
  let extra : ℝ × ℕ := (7,16)
  let origin := ({0} : Set (Vec (Alg k) 16))
  let U (a : ℝ × ℕ) := if a=extra then origin else S a
  have disjoint {a : ℝ × ℕ} (old : a∈oppositeRankTable 8 eightVariableOppositeCost) : a≠extra := by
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
      rw [both.1,both.2,oppositeZeroShift F ψ nt,ite_eq_left rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_natCast]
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
        rw [head,oppositeZeroShift F ψ nt,ite_eq_right nz,mul_zero,norm_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · simpa only [head,ite_false] using cap

/-- The genuine unmasked opposite-scalar Fourier transform on every
original displacement, including zero and all vertex directions. -/
theorem allOriginalOppositeRows (n : ℕ) : ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n) (ψ : AddChar k ℂ),3<ringChar k → geoForm 3 F → singularCodim F 3 →
    exceptionalFour (geometric F) → ψ≠1 →
    rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (quotientFrequencyTable (n-8) allOppositeTable) b 2 := by
  obtain ⟨c,eight⟩ := eightAllRows
  obtain ⟨b,lift⟩ := scalarPiece_quotientRows 8 n c
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo cod model nt
  obtain ⟨_,G,L,onto,eq,geoG,modelG⟩ := residueQuotient char geo model
  have base := eight k G ψ char geoG ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod) modelG nt
  rw [eq]
  simpa only [Set.preimage_univ] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) base

end DimensionGrowth.ExceptionalFour
