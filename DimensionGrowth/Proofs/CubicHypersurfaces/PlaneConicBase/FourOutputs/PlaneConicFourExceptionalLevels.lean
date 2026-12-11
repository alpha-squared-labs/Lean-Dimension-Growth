/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericLevels
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericLevels
import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioFrequencySupportClosure
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import Mathlib.Algebra.MvPolynomial.Funext

/-! The proper cone of exceptional outputs in the generically finite
cases of the count for a maximal linear singular component. The centre fibres are restricted to the marked
plane complement. The entire conic axis is included in the cone so the
plane components of the unrestricted fibres cause no loss. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K]

private theorem exceptionalCone_complexity :
    ∃ b,∀ (K : Type) [Field K] [IsAlgClosed K] (M : NormalForms K 4 4),
      complexity (exceptionalOutputCone M) b := by
  obtain ⟨c,strata⟩ := fibreDimensionStratum_complexity 4 4 13 1
  obtain ⟨b,closure⟩ := RatioLeray.coordinateClosure_uniformComplexity 4 (10+c)
  refine ⟨b,?_⟩
  intro K _ _ M
  let Q (i : Fin 4) : Poly K (4+4) := X (i.castAdd 4)-rename (Fin.natAdd 4) (M.outputs i)
  let T : Chart K (4+4) := ⟨List.ofFn Q,[]⟩
  have bound : T.bounded 4 := by
    refine ⟨by simp [T],?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show f∈List.ofFn Q from by simpa only [T,List.append_nil] using hf)
    exact (totalDegree_sub ..).trans (max_le ((totalDegree_X ..).le.trans (by decide))
      (((totalDegree_rename_le ..).trans (M.quadratic i).totalDegree_le).trans (by decide)))
  have read (w x : Vec K 4) : Fin.append w x∈T.carrier ↔ x∈M.fiber w := by
    simp only [T,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,List.not_mem_nil,false_implies,
      implies_true,and_true,Q,map_sub,eval_X,eval_rename,Function.comp_def,Fin.append_left,Fin.append_right,sub_eq_zero,
      NormalForms.fiber,Set.mem_preimage,Set.mem_singleton_iff,NormalForms.mapValue,_root_.funext_iff]
    exact forall_congr' (fun _ ↦ eq_comm)
  have eq (w : Vec K 4) : {x | Fin.append w x∈T.carrier}=M.fiber w := Set.ext (read w)
  have one := strata K T.carrier (Chart.complexity_carrier bound)
  simp only [eq] at one
  have zero : ((⊥ : Submodule K (Vec K 4)) : Set (Vec K 4))=({0} : Set (Vec K 4)) := Submodule.bot_coe
  have atOrigin : complexity ({0} : Set (Vec K 4)) 10 := zero ▸ quadricZeroCentre_linearSpace_complexity (⊥ : Submodule K (Vec K 4))
  have cx : complexity (exceptionalQuadricOutputs M) (10+c) := complexity_union_add atOrigin one
  exact closure K _ cx

/-- The exceptional outputs of the actual off-plane levels lie on a
bounded algebraic cone of dimension at most two. Its inverse image in
the displacement space has dimension at most three. -/
theorem regularOutputCone :
    ∃ b,∀ (K : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)] (M : NormalForms K 4 4)
      (J : Vec K 3 →ₗ[K] Vec K 4) (A : Mat K 3) (_inj : Function.Injective J)
      (_plane : ∀ i,∃ c : K,∀ z,eval (J z) (M.outputs i)=c*quad A z)
      (w : Vec K 4) (_axis : ∀ p∈J.range,M.mapValue p∈K ∙ w),M.genericallyFinite →
      ∃ C : Set (Vec K 4),complexity C b ∧ closedCone C ∧ dimAtMost C 2 ∧
        dimAtMost (M.mapValue ⁻¹' C) 3 ∧
        ∀ v∉C,dimAtMost {x | x∉J.range ∧ M.mapValue x=v} 0 := by
  classical
  obtain ⟨b,bound⟩ := exceptionalCone_complexity
  refine ⟨b+10,?_⟩
  intro K _ _ _ M J A inj plane w axis gen
  let V := exceptionalOutputCone M
  let W := K ∙ w
  let C := V∪(W : Set (Vec K 4))
  have disjointPoly (v : Vec K 4) (hv : v∉C) :
      ∃ f : Poly K 4,f∈vanishingIdeal K C ∧ eval v f≠0 := by
    have hV : v∉V := fun h ↦ hv (Or.inl h)
    have hW : v∉W := fun h ↦ hv (Or.inr h)
    obtain ⟨f,hf,nf⟩ : ∃ f : Poly K 4,f∈vanishingIdeal K (exceptionalQuadricOutputs M) ∧ eval v f≠0 :=
      not_forall.mp (show ¬ ∀ f ∈ vanishingIdeal K (exceptionalQuadricOutputs M),eval v f=0 from hV)
        |>.imp fun f h ↦ not_imp.mp h
    have hWz : v∉zeroLocus K (vanishingIdeal K (W : Set (Vec K 4))) := by rwa [subspace_zeroLocus]
    obtain ⟨g,hg,ng⟩ : ∃ g : Poly K 4,g∈vanishingIdeal K (W : Set (Vec K 4)) ∧ eval v g≠0 :=
      not_forall.mp (show ¬ ∀ g∈vanishingIdeal K (W : Set (Vec K 4)),eval v g=0 from hWz)
        |>.imp fun g h ↦ not_imp.mp h
    refine ⟨f*g,?_,by rw [map_mul];exact mul_ne_zero nf ng⟩
    rintro y (hy|hy)
    · change eval y (f*g)=0
      rw [map_mul,show eval y f=0 from hy f hf,zero_mul]
    · change eval y (f*g)=0
      rw [map_mul,show eval y g=0 from hg y hy,mul_zero]
  have closed : algebraicSet C := by
    apply Set.Subset.antisymm _ (zeroLocus_vanishingIdeal_le _)
    intro v hz
    by_contra off
    obtain ⟨f,hf,nonzero⟩ := disjointPoly v off
    exact nonzero (hz f hf)
  have conic : closedCone C := ⟨closed,fun a _ hz ↦
    hz.elim (fun h ↦ Or.inl (exceptionalOutputCone_smul M a h)) (fun h ↦ Or.inr (W.smul_mem a h))⟩
  have wd : dimAtMost (W : Set (Vec K 4)) 2 := by
    have cap : finrank K W≤1 := by
      by_cases zero : w=0
      · change finrank K (K ∙ w)≤1
        rw [zero,span_zero_singleton,finrank_bot]
        decide
      · exact (finrank_span_singleton zero).le
    exact Or.inr ⟨finrank K W,subspace_affineDim W,by exact_mod_cast cap.trans (by decide : 1≤2)⟩
  obtain ⟨c,nc,ann⟩ := axisAnnihilator w
  have axisPull : dimAtMost (M.mapValue ⁻¹' (W : Set (Vec K 4))) 3 := by
    apply dimAtMost_subset _ (hypersurface_dimAtMost (d:=3) (linearFlag_pullback_nonzero M c nc))
    intro p hp
    have mem : M.mapValue p∈K ∙ w := hp
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
    change aeval (R:=K) p (aeval M.outputs (linForm c))=0
    rw [comp_aeval_apply,aeval_eq_eval]
    change eval (M.mapValue p) (linForm c)=0
    rw [←hr]
    have read (x : Vec K 4) : eval x (linForm c)=c ⬝ᵥ x := by simp [linForm,dotProduct]
    rw [read,dotProduct_smul,ann,smul_zero]
  refine ⟨C,complexity_union_add (bound K M) (quadricZeroCentre_linearSpace_complexity W),
    conic,dimAtMost_union (exceptionalOutputCone_dimAtMost M gen) wd,
    dimAtMost_union (exceptionalOutputCone_preimage M gen) axisPull,?_⟩
  intro v hv
  let S := {x | x∉J.range ∧ M.mapValue x=v}
  have cap := planeConicFour_markedLevels M J A inj plane v
  have same : S=M.fiber v := by
    ext x
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨fun inside ↦ hv (Or.inr ((show M.mapValue x=v from h) ▸ axis x inside)),h⟩⟩
  change dimAtMost S 1 at cap
  change dimAtMost S 0
  rw [same] at cap ⊢
  rcases cap with empty|⟨r,hr,small⟩
  · exact Or.inl empty
  by_cases nonempty : (M.fiber v).Nonempty
  · by_cases one : r=1
    · exact (hv (Or.inl (zeroLocus_vanishingIdeal_le _ (Or.inr ⟨nonempty,by simpa only [one,Nat.cast_one] using hr⟩)))).elim
    · exact Or.inr ⟨r,hr,by omega⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp nonempty)

end DimensionGrowth.PlaneConicFour
