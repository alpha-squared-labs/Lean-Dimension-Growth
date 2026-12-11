/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRegularRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineDescent

/-! The original endpoint masks force every large fibre to be supported
on an extra projective base point with zero output frequency. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The complement of any base plane is contained in one vector line,
which can be taken to be zero when the complement is empty. -/
theorem sixQuaternary_zeroOffPlane_ray [Infinite k] (M : NormalForms k 4 6)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (van : ∀ x∈U,M.mapValue x=0) :
    ∃ w : Vec k 4,∀ x,M.mapValue x=0 → x∈U ∨ x∈k ∙ w := by
  obtain ⟨E,A,_,one,frame,output⟩ := sixQuaternary_baseLine_quotient M U two (fun P h ↦ van P.rep h)
  have plane (x : Vec k 4) (hx : x 0=0 ∧ x 1=0) : E x∈U := by
    have equal : baseLineCoordinates k ![x 2,x 3]=x := by
      funext i;fin_cases i <;> simp [baseLineCoordinates,hx.1,hx.2]
    simpa only [equal] using frame ![x 2,x 3]
  by_cases extra : ∃ p : Vec k 4,(p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0
  · obtain ⟨p,off,base⟩ := extra
    refine ⟨E p,fun x hx ↦ ?_⟩
    obtain ⟨t,rfl⟩ := E.surjective x
    rcases (baseLineQuotient_zeroFibre A one p off base t).mp ((output t).symm.trans hx) with on|ray
    · exact Or.inl (plane t on)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ray
    exact Or.inr (Submodule.mem_span_singleton.mpr ⟨c,(E.map_smul c p).symm⟩)
  refine ⟨0,fun x hx ↦ Or.inl ?_⟩
  obtain ⟨t,rfl⟩ := E.surjective x
  have base := (output t).symm.trans hx
  exact plane t ⟨by by_contra nz;exact extra ⟨t,Or.inl nz,base⟩,
    by by_contra nz;exact extra ⟨t,Or.inr nz,base⟩⟩

/-- A displacement in the base plane eliminates all centres on that
plane. The other centres have a polynomial parametrization by the
coordinate on the extra ray, the scalar ratio and the scalar sum. -/
theorem baseLine_zeroCentre_onPlane_dimension [IsAlgClosed k] (M : NormalForms k 4 6)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (van : ∀ x∈U,M.mapValue x=0)
    (p : Vec k 4) (hp : p∈U) (v : Vec k 6) : dimAtMost (zeroCentreEndpointFiber M p v) 3 := by
  obtain ⟨w,cover⟩ := sixQuaternary_zeroOffPlane_ray M U two van
  let G : Fin (4+2) → Poly k (3+0) := Fin.append
    (fun i ↦ X 0*C (w i)-X 1*C (p i)) ![(1-X 1)*X 2,X 1*X 2]
  have sub : zeroCentreEndpointFiber M p v⊆parametrizedImage (Set.univ : Set (Vec k 3)) G := by
    intro z hz
    let x := front z
    let b := back z 0
    let r := back z 1
    let s := b+r
    have ns : s≠0 := right_ne_zero_of_mul hz.1.1
    have outside : s • x+r • p∉U := by
      intro member
      have sx : s • x∈U := by simpa only [add_sub_cancel_right] using U.sub_mem member (U.smul_mem r hp)
      have inU : x∈U := by simpa only [smul_smul,inv_mul_cancel₀ ns,one_smul] using U.smul_mem s⁻¹ sx
      exact hz.1.2.1 (van x inU)
    have onRay := (cover (s • x+r • p) (zeroCentre_clearedValue M p v hz)).resolve_left outside
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp onRay
    let u : Vec k 3 := ![a/s,r/s,s]
    refine ⟨u,Set.mem_univ _,Fin.elim0,?_⟩
    have head : Fin.append u (Fin.elim0 : Vec k 0)=u := funext fun _ ↦ Fin.append_left ..
    rw [head]
    funext i
    cases i using Fin.addCases with
    | left j =>
      change eval u (G (j.castAdd 2))=x j
      simp [G,u]
      have eq : a*w j=s*x j+r*p j := congrFun ha j
      field_simp [ns]
      linear_combination eq
    | right j =>
      change eval u (G (j.natAdd 4))=back z j
      fin_cases j
      · change eval u (G ((0:Fin 2).natAdd 4))=b
        rw [show G ((0:Fin 2).natAdd 4)=(1-X 1)*X 2 from Fin.append_right ..]
        simp only [map_mul,map_sub,map_one,eval_X]
        change (1-r/s)*s=b
        rw [sub_mul,one_mul,div_mul_cancel₀ _ ns]
        dsimp [s]
        ring
      · change eval u (G ((1:Fin 2).natAdd 4))=r
        rw [show G ((1:Fin 2).natAdd 4)=X 1*X 2 from Fin.append_right ..]
        simp only [map_mul,eval_X]
        exact div_mul_cancel₀ _ ns
  apply dimAtMost_of_affineDim_le (d:=3) _
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension _ G).trans (by rw [affineDim_univ];norm_num))

/-- Large geometric fibres occur only at zero output frequency and at
a base displacement off the vector plane. In particular this locates a
ground-field displacement whenever the original parameters are rational. -/
theorem sixQuaternary_largeEndpoint_parameters [IsAlgClosed k] (M : NormalForms k 4 6)
    (inf : M.base.Infinite) (U : Submodule k (Vec k 4)) (two : finrank k U=2)
    (van : ∀ x∈U,M.mapValue x=0) (p : Vec k 4) (v : Vec k 6)
    (large : ¬dimAtMost (twoEndpointFiber M p v) 3) : M.mapValue p=0 ∧ v=0 ∧ p∉U := by
  have nonzero := quaternaryNonzeroCentre_dimension M (fun y hy ↦ affineDim_le_of_dimAtMost
    (sixQuaternary_infiniteBase_nonzeroFibre M inf y hy)) p v
  have big : ¬dimAtMost (zeroCentreEndpointFiber M p v) 3 := fun small ↦
    large (twoEndpointFiber_splitCentre M p v ▸ dimAtMost_union nonzero small)
  have hp : M.mapValue p=0 := by
    by_contra nonbase
    exact big (zeroCentreEndpointFiber_fixedU_dimAtMost M p v 2 nonbase
      (sixQuaternary_infiniteBase_zeroFibre_dimension M inf))
  have ex : (zeroCentreEndpointFiber M p v).Nonempty :=
    Set.ne_empty_iff_nonempty.mp (fun empty ↦ big (Or.inl empty))
  exact ⟨hp,zeroCentre_zeroDisplacement_output M p v hp ex,fun on ↦
    big (baseLine_zeroCentre_onPlane_dimension M U two van p on v)⟩

/-- The same ground-field frame puts the six outputs in the quotient
presentation and identifies the displacement and frequency on every
large geometric fibre. Only evaluations at ground-field vectors are
transported across the algebraic closure. -/
theorem sixQuaternary_largeEndpoint_groundFrame {k : Type} [Field k] [IsGalois k (Alg k)]
    (S : Finset k) (size : 2<S.card) (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6)
    (defn : ∀ i,M.outputs i=geometric (H.outputs i)) (inf : M.base.Infinite) :
    ∃ (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6),
      finrank k A.ker=1 ∧ (∀ x,H.mapValue (T x)=A (baseLineQuadraticValue x)) ∧
      ∀ (p : Vec k 4) (v : Vec k 6),¬baseLineSmallEndpoint M (Fin.append p v) →
        ((T.symm p) 0≠0 ∨ (T.symm p) 1≠0) ∧ A (baseLineQuadraticValue (T.symm p))=0 ∧ v=0 := by
  let φ := algebraMap k (Alg k)
  have output (x : Vec k 4) : extendVec φ (H.mapValue x)=M.mapValue (extendVec φ x) := by
    funext i
    change φ (eval x (H.outputs i))=eval _ (M.outputs i)
    rw [defn]
    exact MvPolynomial.map_eval φ x _
  have vanish {m : ℕ} (x : Vec k m) (z : extendVec φ x=0) : x=0 :=
    funext fun i ↦ φ.injective ((congrFun z i).trans (map_zero φ).symm)
  obtain ⟨U,two,van,_⟩ := sixQuaternary_groundBaseLine H M defn inf
  have over (x : Vec k 4) (hx : x∈U) : extendVec φ x∈baseSpace U := Submodule.subset_span ⟨x,hx,rfl⟩
  have base : linearPoints U⊆H.base := fun P h ↦ vanish (H.mapValue P.rep) ((output _).trans (van _ (over _ h)))
  obtain ⟨T,A,_,one,frame,values⟩ := sixQuaternary_baseLine_quotient_of_grid S size H U two base
  refine ⟨T,A,one,values,fun p v high ↦ ?_⟩
  have head : front (Fin.append p v)=p := funext (Fin.append_left p v)
  have tail : back (Fin.append p v)=v := funext (Fin.append_right p v)
  change ¬dimAtMost (twoEndpointFiber M (extendVec φ (front (Fin.append p v))) (extendVec φ (back (Fin.append p v)))) 3 at high
  rw [head,tail] at high
  obtain ⟨hp,hv,outside⟩ := sixQuaternary_largeEndpoint_parameters M inf (baseSpace U)
    ((baseSpace_finrank U).trans two) van (extendVec φ p) (extendVec φ v) high
  have root := vanish (H.mapValue p) ((output p).trans hp)
  refine ⟨?_,(values (T.symm p)).symm.trans (by rwa [T.apply_symm_apply]),vanish v hv⟩
  by_contra! both
  have eq : baseLineCoordinates k ![(T.symm p) 2,(T.symm p) 3]=T.symm p := by
    funext i;fin_cases i <;> simp [baseLineCoordinates,both.1,both.2]
  exact outside (over p (by simpa only [eq,T.apply_symm_apply] using frame ![(T.symm p) 2,(T.symm p) 3]))

end DimensionGrowth
