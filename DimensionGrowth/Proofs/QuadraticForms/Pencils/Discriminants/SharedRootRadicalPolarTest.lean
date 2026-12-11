/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputPolarTest
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputPolarTest
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! A nonsingular binary output on even one radical direction proves
the polar test at transverse rank at least three, including when the
whole output pencil has dimension two. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n R : ℕ}
  {F : Poly k n} {A S H : Submodule k (Vec k n)}

/-- A covector nonzero on the transverse radical cuts a hyperplane
without lowering the transverse rank. Moving three Gram vectors along
that radical gives the required determinant for the original polars. -/
theorem normalFlag_polarTest_of_radicalWitness (hom : F.IsHomogeneous 3) (flag : normalFlag F A S H R)
    (rank : 3≤R) (active : ∀ v∈H, v∉S → ∃ w∈H, ∃ a∈A, w ⬝ᵥ hessian F a *ᵥ v≠0) :
    polarTest F A S H := by
  classical
  obtain ⟨aS,_,_,y,Q,ny,sym,hyper,grad,rad,dim⟩ := flag
  have inRad : A=restrictedMatrixRadical Q S := SetLike.coe_injective
    (rad.trans (Set.ext fun x ↦ (mem_restrictedMatrixRadical Q S x).symm))
  obtain ⟨u,gram⟩ := restrictedGramTriple Q sym S (by rw [←inRad]; omega)
  obtain ⟨j,hj⟩ : ∃ j, y j≠0 := by contrapose! ny; exact funext ny
  let z : Vec k n := Pi.single j 1
  have nz : z ⬝ᵥ y≠0 := by simpa [z] using hj
  have outside : z∉H := fun hz ↦ nz ((dotProduct_comm ..).trans ((Set.ext_iff.mp hyper z).mp hz))
  intro v hv off
  obtain ⟨w,hw,a,ha,hit⟩ := active v hv off
  let f := dotProductEquiv k (Fin n) (hessian F w *ᵥ v)
  let g := f.comp S.subtype
  let D := g.ker.map S.subtype
  have value (s : Vec k n) : f s=w ⬝ᵥ hessian F s *ᵥ v :=
    (dotProduct_comm ..).trans (cubicHessian_triple_swap hom w s v)
  have fa : f a≠0 := (value a).trans_ne hit
  have ng : g≠0 := fun eq ↦ fa (show g ⟨a,aS ha⟩=0 from DFunLike.congr_fun eq _)
  have mem (s : Vec k n) : s∈D ↔ s∈S ∧ f s=0 :=
    ⟨fun ⟨m,hm,e⟩ ↦ e ▸ ⟨m.property,hm⟩,fun h ↦ ⟨⟨s,h.1⟩,h.2,rfl⟩⟩
  have dimD : finrank k D+1=finrank k S := by
    rw [show D=g.ker.map S.subtype from rfl,Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero ng
  let t (i : Fin 3) : Vec k n := (u i).val-(f (u i).val/f a) • a
  have onS (i) : t i∈S := S.sub_mem (u i).property (S.smul_mem _ (aS ha))
  have onD (i) : t i∈D := (mem _).mpr ⟨onS i,by simp [t,div_mul_cancel₀ _ fa]⟩
  have annul (x : Vec k n) (hx : x∈S) : x ⬝ᵥ Q *ᵥ a=0 :=
    ((mem_restrictedMatrixRadical Q S a).mp (inRad ▸ ha)).2 x hx
  have same (i j) : t i ⬝ᵥ Q *ᵥ t j=(u i).val ⬝ᵥ Q *ᵥ (u j).val := by
    have left (x : Vec k n) (hx : x∈S) : a ⬝ᵥ Q *ᵥ x=0 := sym.dotProduct_mulVec_comm.trans (annul x hx)
    simp [t,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,annul _ (u i).property,
      left _ (u j).property,annul _ (aS ha)]
  refine ⟨w,hw,D,Set.ext (fun s ↦ (mem s).trans (by rw [value,hessian_doublePolar]; rfl)),dimD,z,outside,t,onD,?_,aS⟩
  rw [restrictedPolarJacobian]
  have identity : (Matrix.of fun i j ↦ cubicMixedPolar F z (t i) (t j)) =
      (2*(z ⬝ᵥ y)) • (Matrix.of fun i j ↦ (u i).val ⬝ᵥ Q *ᵥ (u j).val) := by
    ext i j
    dsimp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    rw [cubicMixedPolar_matrix]
    change t i ⬝ᵥ cubicHessianMap F z *ᵥ t j=_
    rw [cubicHessianMap_apply hom,cubicHessian_triple_swap hom,
      normalGradient_hessianPair hom sym grad (onS i) (onS j),dotProduct_smul,smul_eq_mul,same]
    ring
  rw [identity,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) nz)) gram

/-- The Hessian of u zw+v w² on the normal plane has determinant
minus u². A radical direction with nonzero u therefore detects every
normal direction and gives the test for the original flag. -/
theorem sharedRootCoordinates_polarTest_of_mixedRadical (hom : F.IsHomogeneous 3) (flag : normalFlag F A S H R)
    (rank : 3≤R) (L V : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective (L.comp H.subtype))
    (kernel : ∀ x : H, L x.val=0 ↔ x.val∈S)
    (formula : ∀ (s : S) (x : H), eval x.val (polar F s.val)=V s.val 0*L x.val 0*L x.val 1+V s.val 1*(L x.val 1)^2)
    (mixed : ∃ a∈A, V a 0≠0) : polarTest F A S H := by
  obtain ⟨a,ha,ua⟩ := mixed
  let N : Mat k 2 := !![0,V a 0;V a 0,2*V a 1]
  have sym : N.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have det : N.det≠0 := by simp [N,Matrix.det_fin_two,ua]
  have diagonal (x : Vec k n) (xh : x∈H) :
      x ⬝ᵥ hessian F a *ᵥ x=1*((L.toMatrix' *ᵥ x) ⬝ᵥ N *ᵥ (L.toMatrix' *ᵥ x)) := by
    have diag : x ⬝ᵥ hessian F a *ᵥ x=2*eval x (polar F a) := by
      rw [←cubicHessianMap_apply hom]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom a)).2.2 x
    rw [L.toMatrix'_mulVec,one_mul,diag,formula ⟨a,flag.1 ha⟩ ⟨x,xh⟩]
    simp [N,mulVec,dotProduct,Fin.sum_univ_two]
    ring
  apply normalFlag_polarTest_of_radicalWitness hom flag rank
  intro v hv off
  have nv : L v≠0 := fun eq ↦ off ((kernel ⟨v,hv⟩).mp eq)
  have nr : N *ᵥ L v≠0 := fun eq ↦ nv (Matrix.mulVec_injective_of_det_ne_zero det (eq.trans (N.mulVec_zero).symm))
  obtain ⟨j,nj⟩ : ∃ j, (N *ᵥ L v) j≠0 := by contrapose! nr; exact funext nr
  obtain ⟨w,hw⟩ := onto (Pi.single j 1)
  have test := polarize_restricted_quadratic (hessian F a) (hessian_isSymm ..) H L.toMatrix' N sym 1 diagonal
    w.val w.property v hv
  have eq : L w.val=Pi.single j 1 := hw
  rw [L.toMatrix'_mulVec,L.toMatrix'_mulVec,eq,one_mul,single_one_dotProduct] at test
  exact ⟨w.val,w.property,a,ha,test.trans_ne nj⟩

/-- For the second plane cut out by the zw coefficient on S, failure
of the polar test forces the first radical into the intersection. -/
theorem sharedRootCoordinates_failedTest_radicalIntersection (hom : F.IsHomogeneous 3) (flag : normalFlag F A S H R)
    (rank : 3≤R) (L V : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective (L.comp H.subtype))
    (kernel : ∀ x : H, L x.val=0 ↔ x.val∈S)
    (formula : ∀ (s : S) (x : H), eval x.val (polar F s.val)=V s.val 0*L x.val 0*L x.val 1+V s.val 1*(L x.val 1)^2)
    (m : Vec k n →ₗ[k] k) (restrict : ∀ s : S, m s.val=V s.val 0) (T : Submodule k (Vec k n)) (sT : S≤T)
    (failed : ¬polarTest F A S H) : A≤S ⊓ (T ⊓ m.ker) := by
  intro a ha
  refine ⟨flag.1 ha,sT (flag.1 ha),?_⟩
  change m a=0
  rw [restrict ⟨a,flag.1 ha⟩]
  by_contra active
  exact failed (sharedRootCoordinates_polarTest_of_mixedRadical hom flag rank L V onto kernel formula ⟨a,ha,active⟩)

end DimensionGrowth
