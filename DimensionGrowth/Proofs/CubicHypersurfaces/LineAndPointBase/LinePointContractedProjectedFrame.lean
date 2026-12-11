/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedResidue
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourOriginalSupports
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourLowJacobian

/-! The contracted rank-one square gives a projected conic frame on the
marked residue open. Both of its actual endpoints have nonzero output. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier PlaneConicFour
variable {k : Type} [Field k] {n b : ℕ} {F : Poly k n}
local notation "Ω" => Alg k

theorem ContractedResidue.model_eq (D : ContractedResidue F b)
    (ind : LinearIndependent Ω D.endpoint.H) : endpointNormalForms D.endpoint ind=D.model := by
  have eh := D.outputs
  have eg := D.residual
  cases eq : D.model
  simp_all [endpointNormalForms]

theorem ContractedResidue.projectedFrame [NeZero (2:Ω)] (D : ContractedResidue F b) :
    Nonempty (ProjectedFrame D.endpoint) := by
  let E := D.endpoint
  let M := D.model
  have ind : LinearIndependent Ω E.H := D.outputs ▸ M.independent
  obtain ⟨J,v,R,inj,nv,factor,_,_,_,_,_,_,off,_,_⟩ := D.marked
  let A := vecMulVec v v
  have rank : A.rank≠0 := by
    intro zero
    obtain ⟨j,nj⟩ := Function.ne_iff.mp nv
    have bot := Submodule.finrank_eq_zero.mp (A.finrank_span_range_row.trans zero)
    have mem : A.row j∈Submodule.span Ω (Set.range A.row) := Submodule.subset_span (Set.mem_range_self j)
    rw [bot] at mem
    exact (mul_ne_zero nj nj) (congrFun (show A.row j=0 from mem) j)
  have factor' (i) : ∃ s : Ω,∀ x,eval (J x) (M.outputs i)=s*quad A x := by
    simpa only [A,squareQuad] using factor i
  obtain ⟨e,N,mark,projected,outputs⟩ := planeConic_markedProjection M J A inj factor'
  have plane (x : Vec Ω 4) : (e.symm x) 0=0 ↔ x∈J.range := by
    constructor
    · intro zero
      refine ⟨Fin.tail (e.symm x),?_⟩
      rw [←mark,show Fin.cons 0 (Fin.tail (e.symm x))=e.symm x from zero ▸ Fin.cons_self_tail (e.symm x),
        e.apply_symm_apply]
    · rintro ⟨z,eq⟩
      rw [←eq,←mark,e.symm_apply_apply]
      rfl
  have axis := liveAxis M (contracted_noBasePlane M D.baseLine D.baseDimension D.exteriorFinite) J A inj e N mark outputs
  refine ⟨⟨ind,D.model_eq ind ▸ D.generic,e,J,A,N,IsSymm.ext (fun _ _ ↦ mul_comm ..),
    Nat.one_le_iff_ne_zero.mpr rank,inj,?_,projected,axis,?_,plane,fun x h z ↦ (off _ h).1 ((plane x).mp z)⟩⟩
  · simpa only [E,D.outputs] using factor'
  · intro x
    change (fun i ↦ eval (e x) (D.endpoint.H i))=_
    rw [D.outputs]
    exact outputs x

/-- On the full original scalar incidence the phase is already the
two-nonzero-output phase, including its polynomial and character. -/
theorem ContractedResidue.reduced_eq_retained [NeZero (2:Ω)] (D : ContractedResidue F b)
    (ind : LinearIndependent Ω D.endpoint.H) (h l : Vec k 8) :
    let E := D.endpoint
    let M := endpointNormalForms E ind
    let j := algebraMap k Ω
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    E.reduced h l true=retainedPhase M E (Fin.append u.2 v) (Fin.append u.1 w) := by
  intro E M j u v w
  have nz (x : Vec Ω 4) (hx : x∈E.normalOpen) : M.mapValue x≠0 := by
    change (endpointNormalForms D.endpoint ind).mapValue x≠0
    rw [D.model_eq ind]
    exact contractedMark_nonzero D.model D.baseLine E D.conjugates D.marked x hx
  have dom : pairedDomain M E.normalOpen u.2 v=retained E.normalOpen u.2 (twoEndpointFiber M u.2 v) := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨hz.1.1,nz _ hz.2.1,nz _ hz.2.2,hz.1.2⟩,hz.2⟩
    · intro hz
      exact ⟨⟨hz.1.1,hz.1.2.2.2⟩,hz.2⟩
  rw [E.reduced_eq_scalarPolynomial h l true,reducedDomain E ind h l,dom,originalOpenPhase E ind h l]

theorem ContractedResidue.emptyBoundary [Fintype k] [NeZero (2:Ω)] (D : ContractedResidue F b)
    (H : EtaleData) (ind : LinearIndependent Ω D.endpoint.H) (ψ : AddChar k ℂ) :
    boundaryRankSupport H D.endpoint ind ∅ ∅ ψ := by
  dsimp only [boundaryRankSupport]
  intro y i hi live
  left
  rwa [←D.reduced_eq_retained ind (front (n:=8) y) (back (m:=8) y)]

end DimensionGrowth.LinePoint
