/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSectionContact
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.PrimeConeJacobianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
import Mathlib.RingTheory.Nullstellensatz

/-! The smooth projective slices in the polar pencil estimates in singular codimension four. A
small singular locus ensures the expected dimension, including for every hyperplane in every
geometric pencil. Thus `Claim.allGeometricSections` applies uniformly at every nonzero frequency. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

/-- The equations pass through the origin. Any component of excessive
dimension would have deficient Jacobian rank everywhere on it, by the
rank bound on a prime component. Krull's height theorem supplies the
opposite inequality. -/
theorem equationSystemDimension_of_singular {k : Type} [Field k] [IsAlgClosed k]
    {n r : ℕ} (fit : r≤n) (fs : Fin r → Poly k n) (origin : ∀ i,eval 0 (fs i)=0)
    (sing : dimAtMost (singularCI fs) (n-r:ℕ)) :
    affineDim {x | ∀ i,eval x (fs i)=0}=↑(n-r) := by
  let S := {x | ∀ i,eval x (fs i)=0}
  let I := vanishingIdeal k S
  have cap : dimAtMost S (n-r:ℕ) := by
    apply dimAtMost_of_affineDim_le
    apply quotientDimension_of_components I
    intro P hp
    have : P.IsPrime := hp.isPrime
    let V := zeroLocus k P
    have idealV : vanishingIdeal k V=P := IsPrime.vanishingIdeal_zeroLocus P
    have sub : V⊆S := fun x hx i ↦ hx (fs i) (hp.le (show fs i∈I from fun _ h ↦ h i))
    have dimV : affineDim V=ringKrullDim (Poly k n ⧸ P) := by rw [affineDim,idealV]
    by_cases covered : V⊆singularCI fs
    · exact dimV.ge.trans ((affineDim_mono covered).trans (affineDim_le_of_dimAtMost sing))
    obtain ⟨x,hx,regular⟩ := Set.not_subset.mp covered
    have rank : r≤(jacobian fs x).rank := le_of_not_gt (fun low ↦ regular ⟨sub hx,low⟩)
    obtain ⟨d,_,size,_⟩ := independent_projective_coordinates P
    have val := jacobian_rank_on_primeSet V (idealV ▸ hp.isPrime) (dimV.trans size) fs
      (fun i _ hy ↦ sub hy i) x hx
    rw [size]
    exact_mod_cast (show d≤n-r by omega)
  have low := equations_lower (List.ofFn fs) (by simpa only [List.forall_mem_ofFn_iff] using origin)
  simp only [List.forall_mem_ofFn_iff,List.length_ofFn] at low
  obtain empty | ⟨d,val,bound⟩ := cap
  · exact ((Set.not_nonempty_iff_eq_empty.mpr empty) ⟨0,origin⟩).elim
  change affineDim S=↑d at val
  change (n:WithBot ℕ∞)≤affineDim S+r at low
  rw [val] at low
  have dn : n≤d+r := by exact_mod_cast low
  exact val.trans (by exact_mod_cast (show d=n-r by omega))

private theorem smoothPair_hyperplane {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (width : 4≤n)
    {Q F : Poly k n} (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3)
    (smooth : dimAtMost (singularCI ![Q,F]) 0) (v : Vec k n) (nv : v≠0) :
    affineDim (homogeneousSection Q F (linForm v))=↑(n-3) ∧
      affineDim {x | x∈homogeneousSection Q F (linForm v) ∧
        (jacobian ![Q,F,linForm v] x).rank<3}≤1 := by
  have contact : dimAtMost (singularCI ![Q,F,linForm v]) 1 :=
    polarSection_arbitraryContact_dimension quad cubic v nv smooth
  have dim := affineDim_le_of_dimAtMost contact
  have zeros : ∀ i,eval 0 (![Q,F,linForm v] i)=0 := by
    intro i;fin_cases i
    · change eval 0 Q=0;rw [eval_zero];exact quad.coeff_eq_zero (d:=0) (by simp)
    · change eval 0 F=0;rw [eval_zero];exact cubic.coeff_eq_zero (d:=0) (by simp)
    · simp [linForm]
  have expected := equationSystemDimension_of_singular (by omega : 3≤n)
    ![Q,F,linForm v] zeros (dimAtMost_of_affineDim_le _ (dim.trans (by exact_mod_cast (show 1≤n-3 by omega))))
  have all (x : Vec k n) : (∀ i,eval x (![Q,F,linForm v] i)=0) ↔ x∈homogeneousSection Q F (linForm v) := by
    simp [Fin.forall_fin_succ,homogeneousSection]
  exact ⟨by simpa only [all,Set.ofPred_mem_eq] using expected,by simpa only [singularCI,all,Nat.cast_one] using dim⟩

/-- On a smooth projective closure, the uncentered joint indicator at
every nonzero frequency satisfies the square-root bound for its full
affine dimension. For five affine variables the exponent is 3/2. -/
theorem fourPolar_smoothProjective_nonzero (sections : Claim.allGeometricSections) (m : ℕ)
    (width : m=4 ∨ m=5) :
    ∃ (p₀ : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (q f : Poly k (m+1)) (v : Vec k m) (ψ : AddChar k ℂ), ψ≠1 → v≠0 →
        q.IsHomogeneous 2 → f.IsHomogeneous 3 →
        dimAtMost (singularCI ![geometric q,geometric f]) 0 →
        ‖phaseSum ψ {y | eval (Fin.snoc y 1) q=0 ∧ eval (Fin.snoc y 1) f=0} (dot v)‖
          ≤ C*residueSize k^(((m:ℝ)-2)/2) := by
  obtain ⟨p,C,cp,estimate⟩ := sections m width
  refine ⟨p,C,cp,?_⟩
  intro k _ _ large q f v ψ nontriv nv qh fh smooth
  let E := Alg k
  let Q := geometric q
  let F := geometric f
  let V := extendVec (algebraMap k E) v
  have wn : 4≤m+1 := by omega
  have quad : Q.IsHomogeneous 2 := qh.map _
  have cubic : F.IsHomogeneous 3 := fh.map _
  have nV : V≠0 := by
    intro eq
    apply nv
    exact funext fun i ↦ (algebraMap k E).injective ((congrFun eq i).trans (map_zero _).symm)
  have full : affineDim {x | eval x Q=0 ∧ eval x F=0}=↑(m-1) := by
    have zero : ∀ i, eval 0 (![Q,F] i)=0 := by
      intro i;fin_cases i
      · change eval 0 Q=0;rw [eval_zero];exact quad.coeff_eq_zero (d:=0) (by simp)
      · change eval 0 F=0;rw [eval_zero];exact cubic.coeff_eq_zero (d:=0) (by simp)
    have dim := equationSystemDimension_of_singular (by omega : 2≤m+1) ![Q,F] zero
      (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost smooth).trans
        (by exact_mod_cast (Nat.zero_le (m+1-2)))))
    simpa [Fin.forall_fin_succ,show m+1-2=m-1 by omega] using dim
  let l₀ : Vec E (m+1) := Pi.single (Fin.last m) 1
  have nl₀ : l₀≠0 := by intro eq;simpa [l₀] using congrFun eq (Fin.last m)
  have boundary : linForm l₀=X (Fin.last m) := by simp [linForm,l₀,Pi.single_apply,ite_mul]
  have infinity := (smoothPair_hyperplane wn quad cubic smooth l₀ nl₀).1
  rw [boundary] at infinity
  have cuts (t : E) := smoothPair_hyperplane wn quad cubic smooth (Fin.snoc V (-t)) (by
    intro eq
    apply nV
    exact funext fun i ↦ by simpa only [Fin.snoc_castSucc,Pi.zero_apply] using congrFun eq i.castSucc)
  have eq (t : E) : linForm (Fin.snoc V (-t)) =
      rename (Fin.castAdd 1) (geometric (linForm v))-MvPolynomial.C t*X (Fin.last m) := by
    have cast (i : Fin m) : Fin.castAdd 1 i=i.castSucc := rfl
    simp only [linForm,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,geometric,map_sum,map_mul,
      map_C,map_X,rename_C,rename_X,V,extendVec,cast,E,map_neg,neg_mul]
    ring
  have power := estimate k large q f v ψ 0 nontriv nv (by decide) qh fh full
    (by simpa only [show m+1-3=m-2 by omega] using infinity) (fun t ↦ by
      have data := cuts t
      rw [eq t] at data
      simpa only [show m+1-3=m-2 by omega,Nat.zero_add,Nat.cast_one] using data)
  simpa only [Nat.cast_zero,add_zero] using power

end DimensionGrowth
