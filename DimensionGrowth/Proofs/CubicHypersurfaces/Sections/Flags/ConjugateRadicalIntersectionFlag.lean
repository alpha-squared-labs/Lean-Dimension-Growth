/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugateRankFourPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! For two distinct quadric spans normal to the same hyperplane, their
sum lies in the cubic. Their intersection consequently has codimension
one in either span. The restricted quadric on that intersection has
radical exactly the sum of the original radicals. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Both mixed polar terms vanish in the cubic addition formula.
Consequently the cubic vanishes on the entire sum of the two spans. -/
theorem sharedFlag_spansSumZero [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A A' S S' H : Submodule k (Vec k n)} {R R' : ℕ}
    (flag : normalFlag F A S H R) (flag' : normalFlag F A' S' H R') :
    ∀ x ∈ (S ⊔ S' : Submodule k (Vec k n)), eval x F=0 := by
  have vanish {A T : Submodule k (Vec k n)} {r : ℕ} (f : normalFlag F A T H r) {x v : Vec k n}
      (hx : x∈T) (hv : v∈H) : eval x (polar F v)=0 := by
    obtain ⟨_,_,_,y,Q,_,_,hyper,gradient,_,_⟩ := f
    have eq : gradientAt F x=quad Q x • y := funext (gradient _ hx)
    rw [eval_polar_eq_dot_gradient]
    change v ⬝ᵥ gradientAt F x=0
    rw [eq,dotProduct_smul,smul_eq_mul,dotProduct_comm v y,show y ⬝ᵥ v=0 from (Set.ext_iff.mp hyper v).mp hv,mul_zero]
  have zero {A T : Submodule k (Vec k n)} {r : ℕ} (f : normalFlag F A T H r) {x : Vec k n} (hx : x∈T) :
      eval x F=0 := by
    have polar := vanish f hx (f.2.1 hx)
    rw [eval_polar_eq_dot_gradient] at polar
    have euler : x ⬝ᵥ gradientAt F x = 3*eval x F := by
      simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
        using congrArg (eval x) hom.sum_X_mul_pderiv
    exact (mul_eq_zero.mp (euler.symm.trans polar)).resolve_left (by norm_num)
  rintro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [cubic_add_polars hom,zero flag hu,zero flag' hv,vanish flag hu (flag'.2.1 hv),vanish flag' hv (flag.2.1 hu)]
  simp

/-- The radical of a form restricted to a hyperplane has dimension
at most one more than the original radical. Its members already
annihilate the hyperplane, so one extra evaluation suffices. -/
theorem restrictedMatrixRadical_hyperplaneBound (Q : Mat k n) (W S : Submodule k (Vec k n))
    (inc : W ≤ S) (dim : finrank k W+1=finrank k S) :
    finrank k (restrictedMatrixRadical Q W) ≤ finrank k (restrictedMatrixRadical Q S)+1 := by
  let N := restrictedMatrixRadical Q W
  obtain ⟨z,hz,off⟩ := Set.not_subset.mp (show ¬(S : Set (Vec k n)) ⊆ W from
    fun h ↦ (by have := Submodule.finrank_mono (show S≤W from h); omega))
  have span : W ⊔ k ∙ z = S := Submodule.eq_of_le_of_finrank_eq
    (sup_le inc ((Submodule.span_singleton_le_iff_mem ..).mpr hz)) ((Submodule.finrank_sup_span_singleton off).trans dim)
  let f := (dotProductEquiv k (Fin n) z).comp (Q.mulVecLin.comp N.subtype)
  have ker : f.ker.map N.subtype ≤ restrictedMatrixRadical Q S := by
    rintro _ ⟨x,hx,rfl⟩
    have ⟨xw,ann⟩ := (mem_restrictedMatrixRadical Q W x.val).mp x.property
    have ortho : S ≤ (dotProductEquiv k (Fin n) (Q *ᵥ x.val)).ker := by
      rw [← span]
      refine sup_le (fun u hu ↦ (dotProduct_comm _ _).trans (ann u hu)) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
      exact (dotProduct_comm _ _).trans (show z ⬝ᵥ Q *ᵥ x.val=0 from hx)
    exact (mem_restrictedMatrixRadical ..).mpr ⟨inc xw,fun u hu ↦ (dotProduct_comm _ _).trans (ortho hu)⟩
  have kernel := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq] at kernel
  have range := f.range.finrank_le.trans_eq (finrank_self k)
  have total := f.finrank_range_add_finrank_ker
  change finrank k N ≤ _
  omega

/-- Restriction to the intersection of two codimension-two spans
produces a new normal flag of rank R-2. Consequently its geometric
radical, the sum of the two original radicals, has codimension R+2. -/
theorem sharedFlag_intersectionFlag [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A A' S S' H : Submodule k (Vec k n)} {R : ℕ}
    (flag : normalFlag F A S H R) (flag' : normalFlag F A' S' H R)
    (width : finrank k S+3=n) (same : finrank k A=finrank k A')
    (radDistinct : A ≠ A') (spanDistinct : S ≠ S') (cross : A ≤ S ⊓ S') (cross' : A' ≤ S ⊓ S')
    (proper : ∃ x ∈ H, eval x F ≠ 0) :
    finrank k (S ⊔ S' : Submodule k (Vec k n))+2=n ∧ finrank k (S ⊓ S' : Submodule k (Vec k n))+4=n ∧
    normalFlag F (A ⊔ A') (S ⊓ S') H (R-2) ∧
    finrank k (A ⊔ A' : Submodule k (Vec k n))+R+2=n ∧ finrank k (A ⊓ A' : Submodule k (Vec k n))+R+4=n := by
  let W := S ⊓ S'
  let T := S ⊔ S'
  have vanish := sharedFlag_spansSumZero hom flag flag'
  obtain ⟨x,hx,nz⟩ := proper
  have th : T < H := lt_of_le_of_ne (sup_le flag.2.1 flag'.2.1) (fun eq ↦ nz (vanish _ (show x ∈ T from eq ▸ hx)))
  obtain ⟨aS,sh,dimH,y,Q,ny,sym,hy,grad,rad,dimA⟩ := flag
  have size' : finrank k A' + R = finrank k S' := by obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := flag'; exact d
  have st : S < T := lt_of_le_of_ne le_sup_left (fun eq ↦
    spanDistinct (Submodule.eq_of_le_of_finrank_eq (eq ▸ (show S'≤T from le_sup_right)) (by omega)).symm)
  have dt := Submodule.finrank_lt_finrank_of_lt th
  have sd := Submodule.finrank_lt_finrank_of_lt st
  have relation := Submodule.finrank_sup_add_finrank_inf_eq S S'
  change finrank k T+finrank k W=_ at relation
  have cut : finrank k W+1=finrank k S := by omega
  have radS : restrictedMatrixRadical Q S=A := by
    ext v; change v ∈ restrictedMatrixRadical Q S ↔ v ∈ (A : Set _)
    rw [rad]; exact mem_restrictedMatrixRadical .. 
  have sub : A ⊔ A' ≤ restrictedMatrixRadical Q W := by
    apply sup_le
    · intro v hv
      exact (mem_restrictedMatrixRadical ..).mpr ⟨cross hv,fun t ht ↦ ((Set.ext_iff.mp rad v).mp hv).2 t ht.1⟩
    · intro v hv
      refine (mem_restrictedMatrixRadical ..).mpr ⟨cross' hv,?_⟩
      intro t ht
      have eq := normalGradient_hessianPair hom sym grad ht.1 (cross' hv).1
      rw [cubicHessian_mul_swap hom,normalFlag_radicalHessian hom flag' hv t ht.2] at eq
      exact (mul_eq_zero.mp ((smul_eq_zero.mp eq.symm).resolve_right ny)).resolve_left (NeZero.ne (2:k))
  have radicalDim := restrictedMatrixRadical_hyperplaneBound Q W S inf_le_left cut
  rw [radS] at radicalDim
  have growth : A < A ⊔ A' := lt_of_le_of_ne le_sup_left fun eq ↦
    radDistinct (Submodule.eq_of_le_of_finrank_eq (eq ▸ (show A'≤A ⊔ A' from le_sup_right)) same.symm).symm
  have larger := Submodule.finrank_lt_finrank_of_lt growth
  have upper := Submodule.finrank_mono sub
  have inside := Submodule.finrank_mono (show A ⊔ A' ≤ W from sup_le cross cross')
  have pair := Submodule.finrank_sup_add_finrank_inf_eq A A'
  have exactRad := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  refine ⟨by change finrank k T+2=n; omega,by change finrank k W+4=n; omega,?_,by omega,by omega⟩
  exact ⟨sup_le cross cross',(show W≤S from inf_le_left).trans sh,dimH,y,Q,ny,sym,hy,fun z hz ↦ grad z hz.1,
    exactRad ▸ Set.ext (fun z ↦ mem_restrictedMatrixRadical Q W z),by change _=finrank k W; omega⟩

/-- The descended normal hyperplane has a nonzero ground-field value,
providing the properness input of the intersection-flag construction. -/
theorem conjugateRadical_intersectionFlag {K : Type} [Field K] [NumberField K] {F : Poly K n}
    (cubic : geoForm 3 F) (H : Submodule K (Vec K n)) {A A' S S' : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ}
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (flag' : normalFlag (geometric F) A' S' (baseSpace H) R)
    (width : finrank (Alg K) S+3=n) (same : finrank (Alg K) A=finrank (Alg K) A')
    (radDistinct : A ≠ A') (spanDistinct : S ≠ S') (cross : A ≤ S ⊓ S') (cross' : A' ≤ S ⊓ S')
    {D : Submodule K (Vec K n)} (sum : baseSpace D=A ⊔ A') :
    normalFlag (geometric F) (baseSpace D) (S ⊓ S') (baseSpace H) (R-2) ∧ finrank K D+R+2=n := by
  obtain ⟨x,hx,nz⟩ := cubic_proper_on_hyperplane cubic H (baseSpace_finrank H ▸ flag.2.2.1)
  let ι := algebraMap K (Alg K)
  have proper : ∃ x ∈ baseSpace H, eval x (geometric F) ≠ 0 := ⟨extendVec ι x,Submodule.subset_span ⟨_,hx,rfl⟩,
    fun zero ↦ nz (ι.injective ((MvPolynomial.map_eval ι x F).trans (zero.trans ι.map_zero.symm)))⟩
  obtain ⟨_,_,newFlag,size,_⟩ := sharedFlag_intersectionFlag (cubic.1.map _) flag flag' width same radDistinct spanDistinct cross cross' proper
  exact ⟨sum ▸ newFlag,by rwa [← sum,baseSpace_finrank] at size⟩

end DimensionGrowth
