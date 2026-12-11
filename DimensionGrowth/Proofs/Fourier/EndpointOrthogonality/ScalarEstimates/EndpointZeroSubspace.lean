/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateFreePlanes

/-! The containing-block criterion in intrinsic subspace language,
with constants uniform across all possible block dimensions. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t m s : ℕ}

theorem endpointFramePlane_finrank (R : Vec k n ≃ₗ[k] (Vec k m × Vec k s)) :
    finrank k (LinearMap.ker ((LinearMap.snd k (Vec k m) (Vec k s)).comp R.toLinearMap)) = m := by
  let L := R.symm.toLinearMap.comp (LinearMap.inl k (Vec k m) (Vec k s))
  have equal : L.range = LinearMap.ker ((LinearMap.snd k (Vec k m) (Vec k s)).comp R.toLinearMap) := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      change (R (R.symm (a,0))).2 = 0
      rw [R.apply_symm_apply]
    · intro hz
      refine ⟨(R z).1,R.injective ?_⟩
      change R (R.symm ((R z).1,0)) = _
      rw [R.apply_symm_apply]
      exact Prod.ext rfl hz.symm
  have injects : Function.Injective L := fun _ _ eq ↦ congrArg Prod.fst (R.symm.injective eq)
  rw [←equal,LinearMap.finrank_range_of_inj injects,finrank_fin_fun]

/-- Adapted rational and geometric frames realizing the same rational
linear subspace in the original coordinates. -/
theorem endpointRationalBlock_frames (W : Submodule k (Vec k n)) (rank : finrank k W = m)
    (size : n = m+s) :
    let ι := algebraMap k (Alg k)
    ∃ (e : Vec k n ≃ₗ[k] (Vec k m × Vec k s))
      (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) m × Vec (Alg k) s)),
        (∀ z, R (extendVec ι z) = (extendVec ι (e z).1,extendVec ι (e z).2)) ∧
        ∀ z, (R z).2 = 0 ↔ z ∈ baseSpace W := by
  subst n
  intro ι
  obtain ⟨V,comp⟩ := W.exists_isCompl
  let split := W.prodEquivOfIsCompl V comp
  have vr : finrank k V = s := by
    have sum := split.finrank_eq
    rw [Module.finrank_prod,rank,finrank_fin_fun] at sum
    omega
  let w := (Module.finBasisOfFinrankEq k W rank).equivFun
  let v := (Module.finBasisOfFinrankEq k V vr).equivFun
  let e := split.symm.trans (w.prodCongr v)
  have which (z : Vec k (m+s)) : (e z).2 = 0 ↔ z ∈ W := by
    change v (split.symm z).2 = 0 ↔ _
    rw [v.map_eq_zero_iff]
    exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero W V comp
  obtain ⟨R,over⟩ := rationalEndpointFrame_scalarExtension e
  let U := LinearMap.ker ((LinearMap.snd (Alg k) (Vec (Alg k) m) (Vec (Alg k) s)).comp R.toLinearMap)
  have incl : baseSpace W ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    change (R (extendVec ι z)).2 = 0
    rw [over,(which z).2 hz]
    ext i; simp [extendVec]
  have eq : baseSpace W = U := Submodule.eq_of_le_of_finrank_eq incl
    ((baseSpace_finrank W).trans (rank.trans (endpointFramePlane_finrank R).symm))
  exact ⟨e,R,over,fun z ↦ by rw [eq]; rfl⟩

/-- No coordinates or dimension must be prescribed for the extra
ground-field block. The support complexity and norm constant are
uniform before the choice of this block or the residue field. -/
theorem fourNormalSingle_of_rationalZeroSubspace (f b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 → complexity E.openSet b →
      (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      (∃ W : Submodule k (Vec k (f+4)), geometricEndpointFreePlane E ≤ baseSpace W ∧
        (∀ w ∈ baseSpace W, eval w (geometric E.F) = 0) ∧
        ∀ w ∈ baseSpace W, ∀ x, x+w ∈ E.openSet ↔ x ∈ E.openSet) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧ (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  classical
  choose C B bound using fun i : Fin 5 ↦ fourNormalSingle_containingCubicZero f i.val (4-i.val) b
  refine ⟨∑ i,|C i|,Finset.univ.sup B,?_⟩
  rintro k _ _ E ψ nontriv odd mask dim ⟨W,incl,zero,saturated⟩
  let h := finrank k W - f
  have low : f ≤ finrank k W := (endpointFramePlane_finrank E.frame).symm.le.trans
    ((Submodule.finrank_mono incl).trans_eq (baseSpace_finrank W))
  have top : finrank k W ≤ f+4 := (Submodule.finrank_le W).trans_eq (finrank_fin_fun k)
  have hh : h ≤ 4 := by dsimp [h]; omega
  let i : Fin 5 := ⟨h,by omega⟩
  have rk : finrank k W = f+i.val := by change _ = f+(finrank k W-f); omega
  obtain ⟨e,R,over,which⟩ := endpointRationalBlock_frames W rk (s := 4-i.val) (by dsimp [i]; omega)
  have inBlock (w) : R.symm (w,0) ∈ baseSpace W := (which _).1 (by rw [R.apply_symm_apply])
  obtain ⟨S,hS,cod,test⟩ := bound i k E e R ψ nontriv odd mask dim over
    (fun a ↦ (which _).2 (incl (show E.frame.symm (a,0) ∈ geometricEndpointFreePlane E from by
      change (E.frame (E.frame.symm (a,0))).2 = 0; rw [E.frame.apply_symm_apply])))
    (fun w ↦ zero _ (inBlock w)) (fun w x ↦ by
      let z := extendVec (algebraMap k (Alg k)) x
      have add : R.symm (w,z) = R.symm (0,z)+R.symm (w,0) := by rw [← map_add]; simp
      change R.symm (w,z) ∈ _ ↔ _
      rw [add,saturated _ (inBlock w)])
  have major : C i ≤ ∑ j,|C j| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |C j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
  refine ⟨S,hS.enlarge (Finset.le_sup (Finset.mem_univ i)),cod,fun l ↦ ⟨(test l).1.trans ?_,(test l).2⟩⟩
  exact mul_le_mul_of_nonneg_right major (by unfold residueSize; positivity)

end DimensionGrowth
