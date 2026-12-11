/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneSectionTrilinear
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints

/-! One nonzero Segre output of the rank-one determinant section in `Claim.ternaryQuadricsOrRankOneSection`.
An entry which is nonzero fixes the second factor when a selected
coordinate of the first factor is given. The same pivot works on the
entire output fibre. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private def segreOutputIndex : Fin 2 → Fin 2 → Fin 4 := ![![0,1],![2,3]]

private theorem segreFour_entry (p : Vec k 4) (i j : Fin 2) :
    segreFourValues p (segreOutputIndex i j)=p (i.castAdd 2)*p (j.natAdd 2) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem segreFour_pivot {w : Vec k 4} (nw : w≠0) : ∃ i j,w (segreOutputIndex i j)≠0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nw
  fin_cases i
  · exact ⟨0,0,hi⟩
  · exact ⟨0,1,hi⟩
  · exact ⟨1,0,hi⟩
  · exact ⟨1,1,hi⟩

/-- On a fixed nonzero matrix level, one pivot coordinate distinguishes
all binary factor pairs. This also describes a nonsplit geometric fibre
after extending scalars. -/
theorem segreFour_fibre_injective {w : Vec k 4} (nw : w≠0) :
    ∃ i : Fin 2,Set.InjOn (fun p : Vec k 4 ↦ p (i.castAdd 2)) {p | segreFourValues p=w} := by
  obtain ⟨i,j,nz⟩ := segreFour_pivot nw
  refine ⟨i,fun p hp q hq same ↦ ?_⟩
  have value (a b : Fin 2) : p (a.castAdd 2)*p (b.natAdd 2)=q (a.castAdd 2)*q (b.natAdd 2) :=
    (segreFour_entry p a b).symm.trans ((congrFun (hp.trans hq.symm) _).trans (segreFour_entry q a b))
  have active : p (i.castAdd 2)*p (j.natAdd 2)≠0 := (segreFour_entry p i j).symm.trans_ne
    ((congrFun hp (segreOutputIndex i j)).trans_ne nz)
  have second (b : Fin 2) : p (b.natAdd 2)=q (b.natAdd 2) :=
    mul_left_cancel₀ (left_ne_zero_of_mul active) ((value i b).trans (congrArg (·*q (b.natAdd 2)) same.symm))
  have first (a : Fin 2) : p (a.castAdd 2)=q (a.castAdd 2) :=
    mul_right_cancel₀ (right_ne_zero_of_mul active) ((value a j).trans (congrArg (q (a.castAdd 2)*·) (second j).symm))
  funext s
  exact Fin.addCases (motive:=fun s : Fin (2+2) ↦ p s=q s) first second s

private def segrePolynomial (k : Type) [Field k] : Fin 4 → Poly k 4 :=
  ![X 0*X 2,X 0*X 3,X 1*X 2,X 1*X 3]

private theorem segrePolynomial_eval (p : Vec k 4) (i : Fin 4) : eval p (segrePolynomial k i)=segreFourValues p i := by
  fin_cases i <;> simp [segrePolynomial,segreFourValues]

/-- Every nonzero geometric level of the Segre map has dimension at
most one even with no further open conditions on its two factors. -/
theorem segreFour_nonzeroFibre_dimension [IsAlgClosed k] (w : Vec k 4) (nw : w≠0) :
    dimAtMost {p : Vec k 4 | segreFourValues p=w} 1 := by
  let Z := {p : Vec k 4 | segreFourValues p=w}
  let C : Chart k 4 := ⟨List.ofFn (fun i : Fin 4 ↦ segrePolynomial k i-MvPolynomial.C (w i)),[]⟩
  have chart : Z=C.carrier := by
    ext p
    change segreFourValues p=w ↔ p∈C.carrier
    constructor
    · intro hp
      refine ⟨?_,by simp [C]⟩
      intro P hP
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
      rw [map_sub,eval_C,segrePolynomial_eval,congrFun hp i,sub_self]
    · intro hp
      funext i
      have h := hp.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      simpa only [map_sub,eval_C,sub_eq_zero,segrePolynomial_eval] using h
  obtain ⟨b,bound⟩ := C.exists_bound
  have constructible : ∃ b,complexity Z b := ⟨_,chart ▸ C.complexity_carrier bound⟩
  obtain ⟨i,inj⟩ := segreFour_fibre_injective nw
  let L : Vec k 4 →ₗ[k] Vec k 1 := LinearMap.pi (fun _ ↦ LinearMap.proj (i.castAdd 2))
  have small (v : Vec k 1) : dimAtMost {p∈Z | L p=v} 0 := by
    apply dimAtMost_zero_of_finite
    apply Set.Subsingleton.finite
    intro p hp q hq
    exact inj hp.1 hq.1 (congrFun (hp.2.trans hq.2.symm) 0)
  have cap := linearProjection_fibre_dimension Z constructible L small
  apply dimAtMost_of_affineDim_le
  exact (by simpa only [Nat.cast_zero,add_zero] using cap : affineDim Z ≤ affineDim (L '' Z)).trans
    ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 1))

/-- Over the whole masked, nonzero Segre level, all allowed values of
the original nonzero scalar add at most one dimension. -/
theorem trilinear_singleEndpoint_dimension {n b : ℕ} (E : Endpoint k n 4 4)
    (tensor : ∀ x,(fun i ↦ eval x (E.H i))=segreFourValues x) (mask : complexity E.openSet b)
    (avoid : ∀ x∈E.normalOpen,segreFourValues x≠0) (v : Vec (Alg k) 4) :
    dimAtMost (singleEndpointIncidence E v) 2 := by
  obtain ⟨B,complex⟩ := singleEndpointIncidence_complexity n 4 4 b
  apply incidence_dimension_over_tail (d:=1) (e:=1) _ ⟨B,complex k E mask v⟩ Set.univ
    (Or.inr ⟨1,affineDim_univ 1,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let w (i : Fin 4) := -(v i)/(a 0)
  let S := {x : Vec (Alg k) 4 | Fin.append x a∈singleEndpointIncidence E v}
  have coordinates (x : Vec (Alg k) 4) (hx : x∈S) : x∈E.normalOpen ∧ segreFourValues x=w := by
    have head : front (Fin.append x a)=x := funext (Fin.append_left x a)
    have last : Fin.append x a (Fin.last 4)=a 0 := Fin.append_right x a 0
    obtain ⟨nz,on,eq⟩ := hx
    rw [last] at nz
    rw [head,last] at eq
    refine ⟨head ▸ on,funext fun i ↦ ?_⟩
    rw [←tensor]
    exact (eq_div_iff nz).mpr ((mul_comm ..).trans (eq i))
  rcases S.eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · exact Or.inl empty
  · have nw : w≠0 := (coordinates x hx).2 ▸ avoid x (coordinates x hx).1
    exact dimAtMost_subset (fun y hy ↦ (coordinates y hy).2) (segreFour_nonzeroFibre_dimension w nw)

end DimensionGrowth
