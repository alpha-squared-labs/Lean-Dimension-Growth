/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedOrbit
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedRegularCentre

/-! The square distinguishing the exterior plane is constructed from the
original four projected outputs. Its zero hyperplane is the linear span
of the complete zero fibre, including nonsplit residue markings. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

private def minorForm (v : Vec k 3) (p : Vec k 4) : Vec k 4 →ₗ[k] k :=
  (p 0) • ((dotProductEquiv k (Fin 3) v).comp (LinearMap.funLeft k k (@Fin.succ 3))) -
    (v ⬝ᵥ Fin.tail p) • LinearMap.proj 0

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem minorForm_apply (v : Vec k 3) (p z : Vec k 4) :
    minorForm v p z=p 0*(v ⬝ᵥ Fin.tail z)-z 0*(v ⬝ᵥ Fin.tail p) := by
  change _-(_*z 0)=_
  rw [mul_comm _ (z 0)]
  rfl

/-- Whenever the second plane is distinct, one linear combination of
the actual outputs is the square of its equation. -/
theorem contractedZeroSpanSquare (M : NormalForms k 4 4) (J : Vec k 3 →ₗ[k] Vec k 4)
    (v : Vec k 3) (inj : Function.Injective J) (nv : v≠0)
    (plane : ∀ i,∃ c : k,∀ z,eval (J z) (M.outputs i)=c*(v ⬝ᵥ z)^2)
    (R : Submodule k (Vec k 4)) (rank : finrank k R=3) (sp : R=span k (M.fiber 0)) :
    R=J.range ∨ ∃ (φ L : Vec k 4 →ₗ[k] k),R=φ.ker ∧ ∀ z,L (M.mapValue z)=(φ z)^2 := by
  classical
  by_cases eq : R=J.range
  · exact Or.inl eq
  right
  have exterior : ∃ x∈M.fiber 0,x∉J.range := by
    by_contra! no
    apply eq
    exact Submodule.eq_of_le_of_finrank_eq (sp ▸ span_le.mpr no)
      (rank.trans ((LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun ..)).symm)
  obtain ⟨x,zero,out⟩ := exterior
  let A := vecMulVec v v
  obtain ⟨e,N,marked,ind,values⟩ := planeConic_markedProjection M J A inj
    (fun i ↦ by simpa only [A,squareQuad] using plane i)
  let p := e.symm x
  have ep : e p=x := e.apply_symm_apply x
  have px : p 0≠0 := by
    intro z
    exact out ⟨Fin.tail p,(marked _).symm.trans ((congrArg e (z ▸ Fin.cons_self_tail p)).trans ep)⟩
  let d := planeConicFiveValues A p
  have nd : d≠0 := fun h ↦ mul_ne_zero px px (congrFun h 1)
  have rankN : N.rank=4 := by
    rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj ind,finrank_fin_fun]
  have sur := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    ((finrank_range_mulVecLin N).trans (rankN.trans (finrank_fin_fun k).symm)))
  have sum := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rankN,finrank_fin_fun] at sum
  have ker : k ∙ d=N.mulVecLin.ker := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem ..).mpr (show N.mulVecLin d=0 from (values p).symm.trans (ep.symm ▸ zero)))
    ((finrank_span_singleton nd).trans (Nat.add_left_cancel (show 4+finrank k N.mulVecLin.ker=4+1 from sum)).symm)
  obtain ⟨L,square⟩ := contractedExteriorSquare v N sur p ker.symm
  let φ := (minorForm v p).comp e.symm.toLinearMap
  have value (z) : L (M.mapValue z)=(φ z)^2 := by
    rw [←e.apply_symm_apply z,values,square,e.apply_symm_apply]
    rw [show φ z=minorForm v p (e.symm z) from rfl,minorForm_apply]
  have sub : R≤φ.ker := by
    rw [sp]
    apply span_le.mpr
    intro z hz
    apply sq_eq_zero_iff.mp
    rw [←value,show M.mapValue z=0 from hz,map_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  let z : Vec k 3 := Pi.single i 1
  have nz : v ⬝ᵥ z≠0 := by simpa [z] using hi
  have proper : φ.ker≠⊤ := by
    intro full
    have atZ : e (Fin.cons 0 z)∈φ.ker := full ▸ Submodule.mem_top
    change minorForm v p (e.symm (e (Fin.cons 0 z)))=0 at atZ
    exact (mul_ne_zero px nz) (by simpa [minorForm_apply] using atZ)
  have upper := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,finrank_fin_fun] at upper
  exact ⟨φ,L,Submodule.eq_of_le_of_finrank_eq sub (by have lower := Submodule.finrank_mono sub;omega),value⟩

variable {F : Type} [Field F] [NeZero (2:Alg F)]
local notation "Ω" => Alg F

omit [NeZero (2:Alg F)] in
/-- No zero endpoint survives either base type or any ordering of
the two residue orbit families. -/
theorem contractedMark_nonzero (M : NormalForms Ω 4 4) (U : Submodule Ω (Vec Ω 4)) (E : Endpoint F 8 4 4)
    (planes : Finset (Submodule Ω (Vec Ω 8))) (mark : contractedMark M U E planes) :
    ∀ z∈E.normalOpen,M.mapValue z≠0 := by
  obtain ⟨J,v,R,_,_,_,_,sub,_,_,which,_,off,_,_⟩ := mark
  intro z hz zero
  rcases which with ⟨_,no⟩|sp
  · obtain ⟨p,hp,_⟩ := outsideRay M U (fun h ↦ (off z hz).1 (sub h)) zero
    exact no ⟨p,hp⟩
  · exact (off z hz).2 (sp ▸ Submodule.subset_span (show z∈M.fiber 0 from zero))

/-- The regular centre bound on the same residue mask used in the
single transform, including all geometric shifts and frequencies. -/
theorem contractedMark_regularDimension (M : NormalForms Ω 4 4) (U : Submodule Ω (Vec Ω 4))
    (E : Endpoint F 8 4 4) (planes : Finset (Submodule Ω (Vec Ω 8))) (mark : contractedMark M U E planes)
    (p v : Vec Ω 4) (S : Set (Vec Ω (4+2))) (cx : ∃ b,complexity S b)
    (actual : S⊆twoEndpointFiber M p v) (endpoint : ∀ z∈S,front z∈E.normalOpen)
    (regular : ∀ z∈S,2<(jacobian M.outputs ((back z 0+back z 1) • front z+back z 1 • p)).rank) :
    dimAtMost S 2 := by
  obtain ⟨J,v₀,R,inj,nv,plane,_,_,_,rank,which,low,off,levels,_⟩ := mark
  apply contractedRegularDimension M J R p v S cx actual (fun z hz h ↦ (regular z hz).not_ge ((low _).mp h))
    (fun z hz ↦ (off _ (endpoint z hz)).2) levels
    (planeConicFour_markedLevels M J (vecMulVec v₀ v₀) inj (fun i ↦ by simpa only [squareQuad] using plane i))
  exact which.elim (fun h ↦ Or.inl h.1) (contractedZeroSpanSquare M J v₀ inj nv plane R rank)

end DimensionGrowth.LinePoint
