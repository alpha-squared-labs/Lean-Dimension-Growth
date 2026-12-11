/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceShapes
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryBaseLineQuadricImage
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenFreePolarCover
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! The cubic image forces both conormal directions at the unique
ternary base point. If its Jacobian has rank at most one, every mixed
term in a quaternary base-line frame belongs to one output line, which
gives a quadratic equation on the image. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
private theorem range_in_line (L : Vec k 3 →ₗ[k] Vec k 4) (low : finrank k L.range≤1) :
    ∃ w : Vec k 4,w≠0 ∧ L.range≤k ∙ w := by
  by_cases bot : L.range=⊥
  · exact ⟨Pi.single 0 1,fun eq ↦ (one_ne_zero : (1:k)≠0) (by simpa using congrFun eq 0),bot ▸ bot_le⟩
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have incl : k ∙ w≤L.range := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
  exact ⟨w,nw,(Submodule.eq_of_le_of_finrank_le incl (by rwa [finrank_span_singleton nw])).ge⟩

/-- Every four-output ternary presentation with cubic image and its
unique marked base point in the stated coordinates is transverse there. -/
theorem singleLine_cubic_ternaryBaseDifferential (M : NormalForms k 4 4) (line : singleLine M.base)
    (e : Vec k 4 ≃ₗ[k] Vec k 4) (Q : Fin 4 → Poly k 3) (quad : ∀ i,(Q i).IsHomogeneous 2)
    (read : ∀ z i,M.mapValue z i=eval (Fin.tail (e z)) (Q i))
    (base : ∀ y,(∀ i,eval y (Q i)=0) ↔ y 0=0 ∧ y 1=0)
    {P : Poly k 4} (cubic : P.IsHomogeneous 3) (np : P≠0)
    (ideal : RingHom.ker (aeval (R:=k) M.outputs).toRingHom=Ideal.span {P}) :
    (jacobian Q (Pi.single 2 1)).rank=2 := by
  let p : Vec k 3 := Pi.single 2 1
  let J := jacobian Q p
  have zero (i) : eval p (Q i)=0 := (base p).mpr (by simp [p]) i
  have grad (i) : quadricHessian k 3 (Q i)*ᵥ p=J i := quadricHessianEval_gradient (quad i) p
  have null : p∈J.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    have diag := (quadricHessian_spec (quad i)).2.2 p
    change p ⬝ᵥ quadricHessian k 3 (Q i)*ᵥ p=_ at diag
    rw [grad,zero,mul_zero,dotProduct_comm] at diag
    exact diag
  have sl : k ∙ p≤J.mulVecLin.ker := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr null)
  have pn : p≠0 := fun eq ↦ (one_ne_zero : (1:k)≠0) (by simpa [p] using congrFun eq 2)
  have ker : 1≤finrank k J.mulVecLin.ker := (show finrank k (k ∙ p)=1 from finrank_span_singleton pn) ▸ Submodule.finrank_mono sl
  have ranks := J.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at ranks
  change J.rank=2
  suffices ¬J.rank≤1 by omega
  intro low
  obtain ⟨w,nw,cover⟩ := range_in_line J.mulVecLin (by rwa [finrank_range_mulVecLin])
  obtain ⟨U,two,eq⟩ := normalForms_singleLine_zeroFiber M line
  have vanish (v) (hv : v∈U) : M.mapValue v=0 := (Set.ext_iff.mp eq v).mpr hv
  obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M U two vanish
  have col (x y : Vec k 2) : D.columns x y∈k ∙ w := by
    let u := Fin.tail (e (D.source (x,0)))
    let v := Fin.tail (e (D.source (0,y)))
    have coords := (base v).mp (fun i ↦ (read (D.source (0,y)) i).symm.trans (congrFun (vanish _ ((marked 0 y).mpr rfl)) i))
    have dir : v=v 2 • p := by
      funext i
      fin_cases i <;> simp [p,coords.1,coords.2]
    have inc : Fin.tail (e (D.source (x,y)))=u+v := by
      have split : D.source (x,y)=D.source (x,0)+D.source (0,y) := by rw [←map_add]; congr 1; ext <;> simp
      rw [split,map_add]
      rfl
    have mix : D.columns x y=v 2 • (J*ᵥu) := by
      funext i
      have s := congrFun (D.split_columns x y) i
      change _=_+D.columns x y i at s
      rw [read,read,inc,quadric_normalIncrement (quad i),
        show eval v (Q i)=0 from (base v).mpr coords i,add_zero] at s
      have bil : ((quadricHessian k 3 (Q i))*ᵥv) ⬝ᵥ u=v 2*(J*ᵥu) i := by
        conv_lhs => rw [dir,mulVec_smul,smul_dotProduct,grad]
        rfl
      exact (add_left_cancel s).symm.trans bil
    rw [mix]
    exact Submodule.smul_mem _ _ (cover ⟨u,rfl⟩)
  obtain ⟨R,nr,hr,rel⟩ := D.fixedOutput_quadraticRelation w nw col
  have dvd : P∣R := Ideal.mem_span_singleton.mp (ideal ▸ (show R∈RingHom.ker (aeval (R:=k) M.outputs).toRingHom from rel))
  have degree := totalDegree_le_of_dvd_of_isDomain dvd nr
  rw [cubic.totalDegree np,hr.totalDegree nr] at degree
  omega

end DimensionGrowth
