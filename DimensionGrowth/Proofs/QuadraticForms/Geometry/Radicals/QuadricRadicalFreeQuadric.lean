/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFiveRadicalSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! On a free scalar family all radical frequencies vanish. One actual
radical quadric cuts the independent normal-displacement coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricRadical_subsystemFreeSupport {k : Type} [Field k] {N : ℕ}
    (M : Mat k N) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (E₀ : Submodule k M.mulVecLin.ker) (sing : 0<finrank k E₀) :
    let n := N+3
    ∃ T : Set (Vec (Alg k) (n+n)),complexity T ((n+n)+((n+n)+2)+1) ∧
      codimAtLeast T (finrank k E₀+1) ∧ ∀ (d v : Vec k N) (p η : Vec k 3),
      (∀ c∈E₀, c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0) →
        geomGrid T (Fin.append (Fin.append d p) (Fin.append v η)) := by
  intro n
  let V := E₀.map M.mulVecLin.ker.subtype
  have re : finrank k E₀=finrank k V := (Submodule.equivMapOfInjective _ M.mulVecLin.ker.injective_subtype E₀).finrank_eq
  let W := coordinateAnnihilator V
  let f : Vec k (n+n) →ₗ[k] Vec k 3 := LinearMap.pi fun i : Fin 3 ↦ LinearMap.proj ((i.natAdd N).castAdd n)
  let g : Vec k (n+n) →ₗ[k] Vec k N := LinearMap.pi fun i : Fin N ↦ LinearMap.proj ((i.castAdd 3).natAdd n)
  let J := W.mkQ.comp g
  let a (d v : Vec k N) (p η : Vec k 3) := Fin.append (Fin.append d p) (Fin.append v η)
  have ff (d v p η) : f (a d v p η)=p := by funext i;change Fin.append _ _ _=_;rw [Fin.append_left,Fin.append_right]
  have gg (d v p η) : g (a d v p η)=v := by funext i;change Fin.append _ _ _=_;rw [Fin.append_right,Fin.append_left]
  have sur : Function.Surjective J := by
    intro x
    obtain ⟨v,rfl⟩ := W.mkQ_surjective x
    exact ⟨a 0 v 0 0,congrArg W.mkQ (gg ..)⟩
  have dims := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun] at dims
  have ann := coordinateAnnihilator_rank V
  have quo := W.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at quo
  change finrank k V+finrank k W=N at ann
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show E₀≠⊥ from fun eq ↦ by rw [eq,finrank_bot] at sing;omega)
  let c : M.mulVecLin.ker := u
  let Q := quadricRadicalOutputMap M B c
  obtain ⟨s,ns⟩ : ∃ s : Vec k 3,eval s Q≠0 := by
    by_contra! all
    exact nu (Subtype.ext (ess u.val u.property fun t ↦ (quadricRadicalOutput_eval M B c t).symm.trans (all t)))
  let E := baseSpace J.ker
  let P := geometric (linearPullback f Q)
  let T := {z : Vec (Alg k) (n+n) | z∈E ∧ eval z P=0}
  let ι := algebraMap k (Alg k)
  have ev (d v p η) : eval (extendVec ι (a d v p η)) P=ι (eval p Q) := by
    calc
      _ = ι (eval (a d v p η) (linearPullback f Q)) := (map_eval ι (a d v p η) _).symm
      _ = _ := by rw [eval_linearPullback,ff]
  have enter (d v p η) (hv : v∈W) : extendVec ι (a d v p η)∈E := by
    apply Submodule.subset_span
    refine ⟨_,?_,rfl⟩
    change W.mkQ (g (a d v p η))=0
    rw [gg]
    exact (Submodule.Quotient.mk_eq_zero W).mpr hv
  have ed : finrank (Alg k) E=finrank k J.ker := baseSpace_finrank _
  have pos : finrank k E₀+1≤n+n := by dsimp [n];omega
  have rank : finrank (Alg k) E≤n+n-(finrank k E₀+1)+1 := by omega
  have cut := subspaceCut_dimension E P rank (fun _ ↦ ⟨_,enter 0 0 s 0 W.zero_mem,
    (ev 0 0 s 0).symm ▸ (map_ne_zero ι).mpr ns⟩)
  obtain ⟨fs,len,hom,locus⟩ := subspace_boundedLinearEquations E
  let U : Chart (Alg k) (n+n) := ⟨P::fs,[]⟩
  have carrier : U.carrier=T := by
    ext z
    change (∀ q∈P::fs, eval z q=0) ∧ (∀ q∈([] : List _),eval z q≠0) ↔ z∈E ∧ eval z P=0
    rw [←SetLike.mem_coe,←locus,zeroLocus_span]
    simp [MvPolynomial.aeval_eq_eval,and_comm]
  have hp : P.IsHomogeneous 2 := (homogeneous_linearPullback f
    (quadricRadicalOutput_homogeneous M B bh Q ⟨c,rfl⟩)).map _
  refine ⟨T,carrier ▸ Chart.complexity_carrier (b:=(n+n)+2) (U:=U) ⟨by simp [U];omega,?_⟩,
    Or.inr ⟨pos,affineDim_le_of_dimAtMost cut⟩,?_⟩
  · intro q hq
    rcases (by simpa [U] using hq : q=P ∨ q∈fs) with rfl|mem
    · exact hp.totalDegree_le.trans (by omega)
    · exact (hom q mem).totalDegree_le.trans (by omega)
  · intro d v p η free
    refine ⟨enter d v p η ((mem_coordinateAnnihilator _ v).mpr ?_),
      (ev d v p η).trans ((free c hu).2 ▸ map_zero ι)⟩
    rintro x ⟨u,mem,rfl⟩
    exact (dotProduct_comm v u.val).trans (free u mem).1

theorem quadricRadical_freeQuadricSupport {k : Type} [Field k] {N : ℕ}
    (M : Mat k N) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (sing : M.rank<N) :
    let n := N+3
    ∃ T : Set (Vec (Alg k) (n+n)),complexity T ((n+n)+((n+n)+2)+1) ∧
      codimAtLeast T (N-M.rank+1) ∧ ∀ (d v : Vec k N) (p η : Vec k 3),
      (∀ c : M.mulVecLin.ker, c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0) →
        geomGrid T (Fin.append (Fin.append d p) (Fin.append v η)) := by
  intro n
  have rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rk
  have dim : finrank k (⊤ : Submodule k M.mulVecLin.ker)=N-M.rank := by rw [finrank_top];omega
  obtain ⟨T,cx,cd,hit⟩ := quadricRadical_subsystemFreeSupport M B bh ess ⊤ (by rw [dim];omega)
  refine ⟨T,cx,dim ▸ cd,fun d v p η free ↦ hit d v p η (fun c _ ↦ free c)⟩

end DimensionGrowth
