/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedContact
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothFiveRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothFiveRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSimultaneousSliceGraphs

/-! Nonzero Fourier coefficients on a projective quadratic-cubic slice
with isolated singularities. The exceptional affine frequency set tests
every member of the pencil over the algebraic closure. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Off the projected jump the exponent is `(m-2)/2`. On the jump it is
`(m-1)/2`; the jump has codimension two in the original affine frequencies. -/
theorem fourPolar_isolatedProjective_nonzero (sections : Claim.allGeometricSections) (m : ℕ)
    (width : m=4 ∨ m=5) : ∃ (b p₀ : ℕ) (C : ℝ), 0<C ∧
      ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k → ∀ (q f : Poly k (m+1)),
      q.IsHomogeneous 2 → f.IsHomogeneous 3 → dimAtMost (singularCI ![geometric q,geometric f]) 1 →
      fourPolarCommonCritical (geometric q) (geometric f)⊆{0} →
      ∃ S : Set (Vec (Alg k) m), complexity S b ∧ codimAtLeast S 2 ∧
        ∀ (v : Vec k m) (ψ : AddChar k ℂ), ψ≠1 → v≠0 →
          let a : ℕ := if extendVec (algebraMap k (Alg k)) v∈S then 1 else 0
          ‖phaseSum ψ {y | eval (Fin.snoc y 1) q=0 ∧ eval (Fin.snoc y 1) f=0} (dot v)‖ ≤
            C*residueSize k^(((m:ℝ)-2+a)/2) := by
  obtain ⟨p,C,cp,estimate⟩ := sections m width
  obtain ⟨b,jump⟩ := fourPolar_isolatedPencilJump m (by omega)
  refine ⟨b,max p 3,C,cp,?_⟩
  intro k _ _ high q f qh fh sing critical
  let E := Alg k
  let Q := geometric q
  let F := geometric f
  have char : 3<ringChar E := ((le_max_right p 3).trans_lt high).trans_eq (Algebra.ringChar_eq k E)
  have nonzero (j : ℕ) (pos : 0<j) (small : j≤3) : (j:E)≠0 := fun zero ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec E j).mp zero))
  let _ : NeZero (2:E) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let _ : NeZero (3:E) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  have quad : Q.IsHomogeneous 2 := qh.map _
  have cubic : F.IsHomogeneous 3 := fh.map _
  obtain ⟨_,_,full⟩ := fourPolar_pairExpected (d:=1) (by omega) quad cubic (by omega) sing
  obtain ⟨S,complex,cod,outside⟩ := jump E Q F quad cubic (dimAtMost_of_affineDim_le _ full.le) sing critical
  refine ⟨S,complex,cod,?_⟩
  intro v ψ nontriv nv a
  let V := extendVec (algebraMap k E) v
  have nV : V≠0 := fun eq ↦ nv (funext fun i ↦ (algebraMap k E).injective ((congrFun eq i).trans (map_zero _).symm))
  have proper (l : Vec E (m+1)) (nl : l≠0) := fourPolar_isolatedHyperplaneDimension (by omega) quad cubic sing l nl
  let l₀ : Vec E (m+1) := Pi.single (Fin.last m) 1
  have nl₀ : l₀≠0 := by intro eq;simpa [l₀] using congrFun eq (Fin.last m)
  have hz : linForm l₀=X (Fin.last m) := by simp [linForm,l₀,Pi.single_apply,ite_mul]
  have zeroCut := proper l₀ nl₀
  rw [hz] at zeroCut
  apply estimate k ((le_max_left ..).trans_lt high) q f v ψ a nontriv nv (by dsimp [a];split <;> decide) qh fh
    (by simpa only [show m+1-2=m-1 by omega] using full)
    (by simpa only [show m+1-3=m-2 by omega] using zeroCut)
  intro t
  let w : Vec E (m+1) := Fin.snoc V (-t)
  have nw : w≠0 := by
    intro zero
    exact nV (funext fun i ↦ by simpa only [w,Fin.snoc_castSucc,Pi.zero_apply] using congrFun zero i.castSucc)
  have bound : dimAtMost (polarFrequencySingular Q F w) (a+1:ℕ) := by
    by_cases bad : V∈S
    · rw [show a=1 from ite_eq_left bad]
      exact polarSection_arbitraryContact_dimension quad cubic w nw sing
    · rw [show a=0 from ite_eq_right bad]
      exact outside V bad (-t)
  have eq : linForm w=rename (Fin.castAdd 1) (geometric (linForm v))-MvPolynomial.C t*X (Fin.last m) := by
    have cast (i : Fin m) : Fin.castAdd 1 i=i.castSucc := rfl
    simp only [w,linForm,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,geometric,map_sum,map_mul,
      map_C,map_X,rename_C,rename_X,V,extendVec,cast,E,map_neg,neg_mul]
    ring
  have dim := proper w nw
  have cap := affineDim_le_of_dimAtMost bound
  change affineDim (singularCI ![Q,F,linForm w])≤_ at cap
  rw [eq] at dim cap
  exact ⟨by simpa only [show m+1-3=m-2 by omega] using dim,
    by simpa [homogeneousSection,singularCI,Fin.forall_fin_succ,Q,F] using cap⟩

end DimensionGrowth
