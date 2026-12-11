/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineCubicModel
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLineBinary
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.RelativeBinarySectionHeight
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicHessianDiscriminant
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubeHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoDoubleFactor
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.SquarePolarFlagHeight

/-! On the common zero plane of the five outputs, the residual cubic is
binary in the radical coordinate and the third active coordinate. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] {n : ℕ}

@[expose] def axes : Vec k 2 →ₗ[k] Vec k 4 :=
  LinearMap.pi ![LinearMap.proj 0,0,0,LinearMap.proj 1]

/-- Restriction to the plane with normal coordinates (w,0,0,z). -/
@[expose] def binaryRestriction (G : Poly k 4) : Poly k 2 := linearPullback axes G

private def readBinary (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) : Vec k n →ₗ[k] Vec k 2 :=
  (LinearMap.funLeft k k (![0,3] : Fin 2 → Fin 4)).comp ((LinearMap.snd k _ _).comp L)

private theorem restrictionData (F : Poly k n) (G : Poly k 4)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (onto : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G)
    {S T : Submodule k (Vec k n)} (free : ∀ v,v∈S ↔ (L v).2=0)
    (base : ∀ v,v∈T ↔ (L v).2 1=0 ∧ (L v).2 2=0) :
    Function.Surjective ((readBinary L).comp T.subtype) ∧
    (∀ x∈T,readBinary L x=0 ↔ x∈S) ∧
    (∀ x∈T,eval x F=eval (readBinary L x) (binaryRestriction G)) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    obtain ⟨v,hv⟩ := onto (0,axes y)
    have inside : v∈T := (base _).mpr (by rw [hv];exact ⟨rfl,rfl⟩)
    refine ⟨⟨v,inside⟩,?_⟩
    change (fun i : Fin 2 ↦ (L v).2 (![0,3] i))=y
    rw [hv]
    exact funext fun i ↦ by fin_cases i <;> rfl
  · intro x hx
    obtain ⟨X,Y⟩ := (base x).mp hx
    rw [free]
    exact ⟨fun z ↦ funext fun i ↦ by fin_cases i <;> first | exact X | exact Y | exact congrFun z 0 | exact congrFun z 1,
      fun z ↦ funext fun i ↦ congrFun z (![0,3] i)⟩
  · intro x hx
    obtain ⟨X,Y⟩ := (base x).mp hx
    have coords : axes (readBinary L x)=(L x).2 := by
      funext j
      fin_cases j <;> first | rfl | exact X.symm | exact Y.symm
    have zero : ternarySquareCentreMap (Fin.tail (L x).2)=0 := by
      funext j
      fin_cases j <;> simp [ternarySquareCentreMap,Fin.tail,X,Y]
    rw [form,zero,show dot (L x).1 0=0 from dotProduct_zero _,zero_add,binaryRestriction,eval_linearPullback,coords]

set_option maxHeartbeats 600000 in
/-- Geometric squarefreeness of the explicit binary polynomial is
equivalent to the intrinsic squarefreeness of the quotient T/S. -/
theorem binarySquarefree_iff [CharZero k] (F : Poly k n) (G : Poly k 4)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (cubic : G.IsHomogeneous 3) (onto : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G)
    {S T : Submodule k (Vec k n)} (free : ∀ v,v∈S ↔ (L v).2=0)
    (base : ∀ v,v∈T ↔ (L v).2 1=0 ∧ (L v).2 2=0) :
    binarySquarefreeOn F S T ↔ Squarefree (geometric (binaryRestriction G)) := by
  obtain ⟨sur,ker,values⟩ := restrictionData F G L onto form free base
  exact binarySquarefreeOn_iff_frame F S T ((readBinary L).comp T.subtype) _ sur
    (homogeneous_linearPullback axes cubic) (fun x ↦ ker x x.property) (fun x ↦ values x x.property)

/-- Each squarefree restriction gives the original small-kernel height
at the same field and independently of the normal coordinate frame. -/
theorem binarySquarefree_height (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4)
      (S T : Submodule K (Vec K n)), F.IsHomogeneous 3 → G.IsHomogeneous 3 → Function.Surjective L →
      (∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) →
      (∀ v,v∈S ↔ (L v).2=0) → (∀ v,v∈T ↔ (L v).2 1=0 ∧ (L v).2 2=0) →
      Squarefree (geometric (binaryRestriction G)) →
      planeHeight S≤C*coeffHeight F^(2/3:ℝ)*planeHeight T := by
  obtain ⟨C,one,price⟩ := relativeSquarefreeBinary_sectionHeight K n
  refine ⟨C,one,?_⟩
  intro F G L S T hom cubic onto form free base squarefree
  apply price F S T hom (fun x hx ↦ (base x).mpr ⟨congrFun ((free x).mp hx) 1,congrFun ((free x).mp hx) 2⟩)
  exact (binarySquarefree_iff F G L cubic onto form free base).mpr squarefree

/-- A zero binary restriction is detected on the original codimension-two plane. -/
theorem binaryRestriction_zero_iff [CharZero k] (F : Poly k n) (G : Poly k 4)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (onto : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G)
    {T : Submodule k (Vec k n)} (base : ∀ v,v∈T ↔ (L v).2 1=0 ∧ (L v).2 2=0) :
    binaryRestriction G=0 ↔ ∀ x∈T,eval x F=0 := by
  let S := ((LinearMap.snd k (Vec k 5) (Vec k 4)).comp L).ker
  obtain ⟨onto,_,val⟩ := restrictionData F G L onto form (S:=S) (fun _ ↦ Iff.rfl) base
  constructor
  · intro z x hx
    rw [val _ hx,z,map_zero]
  intro all
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact (val _ x.property).symm.trans ((all _ x.property).trans (map_zero _).symm)

/-- A binary cubic with a repeated geometric factor already has both linear
factors over the ground field. The repeated root may be at infinity. -/
theorem binaryRepeated_factors [CharZero k] {B : Poly k 2} (hom : B.IsHomogeneous 3)
    (nz : B≠0) (bad : ¬Squarefree (geometric B)) :
    ∃ z u : Vec k 2 →ₗ[k] k, ∀ x, eval x B=(z x)^2*u x := by
  let ι := algebraMap k (Alg k)
  have gn : geometric B≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nz
  obtain ⟨W,J,hw,hj,pair⟩ := cubic_squareFactor_of_not_squarefree (hom.map ι) gn bad
  obtain ⟨s,rfl⟩ := homogeneous_one hw
  obtain ⟨t,rfl⟩ := homogeneous_one hj
  obtain ⟨a,b,c,d,_,value⟩ := binaryTensor_entries hom
  have expanded (x y : k) : ι a*(ι x)^3 + 3*ι b*(ι x)^2*ι y + 3*ι c*ι x*(ι y)^2 + ι d*(ι y)^3 =
      6*(s 0*ι x+s 1*ι y)^2*(t 0*ι x+t 1*ι y) := by
    let v : Vec k 2 := ![x,y]
    have h := congrArg ι (value v).symm
    rw [map_mul,MvPolynomial.map_eval,pair] at h
    simpa [v,linForm,Fin.sum_univ_two,mul_assoc,map_ofNat] using h
  have h0 := expanded 1 0
  have h1 := expanded 0 1
  have hp := expanded 1 1
  have hm := expanded 1 (-1)
  simp only [map_one,map_neg,map_zero,one_pow,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
    mul_zero,mul_one,add_zero,zero_add] at h0 h1 hp hm
  have bval : ι b=2*(s 0^2*t 1+2*s 0*s 1*t 0) := by
    linear_combination hp/6-hm/6-h1/3
  have cval : ι c=2*(s 1^2*t 0+2*s 0*s 1*t 1) := by
    linear_combination hp/6+hm/6-h0/3
  have disc : (b*c-a*d)^2-4*(b^2-a*c)*(c^2-b*d)=0 := by
    apply ι.injective
    simp only [map_sub,map_mul,map_pow,map_ofNat,map_zero,h0,h1,bval,cval]
    ring
  obtain ⟨l,m,u,v,factor⟩ := repeatedFactor a b c d disc
  refine ⟨dotProductEquiv k _ ![l,m],(6:k)⁻¹ • dotProductEquiv k _ ![u,v],fun x ↦ ?_⟩
  change eval x B=(![l,m] ⬝ᵥ x)^2*((6:k)⁻¹*(![u,v] ⬝ᵥ x))
  simp only [dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination ((value x).trans (factor (x 0) (x 1)))/6

private theorem relativeCut_dim {V : Submodule k (Vec k n)} {z : Vec k n →ₗ[k] k}
    (active : ∃ x∈V, z x≠0) : finrank k (V ⊓ z.ker : Submodule k (Vec k n))+1=finrank k V := by
  obtain ⟨x,hx,nx⟩ := active
  have nonzero : z.comp V.subtype≠0 := fun h ↦ nx (DFunLike.congr_fun h (⟨x,hx⟩ : V))
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  rwa [LinearMap.ker_comp,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at dim

/-- For a repeated nonzero restriction the repeated factor cuts a rational
hyperplane D in T. A double root and a distinct simple root control the
product of the heights of S and D. A triple root controls the height of D. -/
theorem binaryRepeated_height (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4)
      (S T : Submodule K (Vec K n)), F.IsHomogeneous 3 → G.IsHomogeneous 3 → Function.Surjective L →
      (∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) →
      (∀ v,v∈S ↔ (L v).2=0) → (∀ v,v∈T ↔ (L v).2 1=0 ∧ (L v).2 2=0) →
      binaryRestriction G≠0 → ¬Squarefree (geometric (binaryRestriction G)) →
      ∃ (z u : Vec K n →ₗ[K] K) (D : Submodule K (Vec K n)), S≤D ∧ D=T ⊓ z.ker ∧
        finrank K D+1=finrank K T ∧ (∀ x∈T,eval x F=(z x)^2*u x) ∧
        ((D ⊓ u.ker=S ∧ (∃ v∈D,u v≠0) ∧ planeHeight S*planeHeight D≤C*coeffHeight F*planeHeight T^2) ∨
         (∃ a : K,a≠0 ∧ (∀ x∈T,eval x F=a*(z x)^3) ∧ planeHeight D^3≤C*coeffHeight F*planeHeight T^3)) := by
  obtain ⟨c,hc,pure⟩ := relativeCube_height K n 2
  obtain ⟨d,_,mixed⟩ := squarePolarFlag_height K n 3 2
  refine ⟨max c d,hc.trans (le_max_left ..),?_⟩
  intro F G L S T hom cubic onto form free base nonzero bad
  obtain ⟨sur,ker,values⟩ := restrictionData F G L onto form free base
  obtain ⟨l,m,factors⟩ := binaryRepeated_factors (homogeneous_linearPullback axes cubic) nonzero bad
  let z := l.comp (readBinary L)
  let u := m.comp (readBinary L)
  let D := T ⊓ z.ker
  have sub : S≤T := fun v hv ↦ (base v).mpr ⟨congrFun ((free v).mp hv) 1,congrFun ((free v).mp hv) 2⟩
  have small : S≤D ⊓ u.ker := by
    intro v hv
    have zero := (ker v (sub hv)).mpr hv
    exact ⟨⟨sub hv,show l (readBinary L v)=0 from zero ▸ l.map_zero⟩,show m (readBinary L v)=0 from zero ▸ m.map_zero⟩
  have sectionEq (x) (hx : x∈T) : eval x F=(z x)^2*u x := (values x hx).trans (factors _)
  have existsPoint : ∃ x∈T,eval x F≠0 := by
    by_contra! vanish
    exact nonzero ((binaryRestriction_zero_iff F G L onto form base).mpr vanish)
  obtain ⟨p,pt,pv⟩ := existsPoint
  have zp : z p≠0 := fun h ↦ pv ((sectionEq p pt).trans (by rw [h,zero_pow (by decide : 2≠0),zero_mul]))
  have up : u p≠0 := fun h ↦ pv ((sectionEq p pt).trans (by rw [h,mul_zero]))
  let Q := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp ((LinearMap.snd K _ _).comp L)
  have ontoQ : Function.Surjective Q := by
    intro x
    obtain ⟨y,hy⟩ := onto (0,![0,x 0,x 1,0])
    refine ⟨y,?_⟩
    change (fun i ↦ (L y).2 (![1,2] i))=x
    rw [hy]
    exact funext fun i ↦ by fin_cases i <;> rfl
  have tk : Q.ker=T := by
    ext x
    rw [base]
    exact ⟨fun h ↦ ⟨congrFun (show Q x=0 from h) 0,congrFun (show Q x=0 from h) 1⟩,
      fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  have td := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoQ,finrank_top,finrank_fin_fun,tk,finrank_fin_fun] at td
  have dd := relativeCut_dim (V:=T) (z:=z) ⟨p,pt,zp⟩
  change finrank K D+1=finrank K T at dd
  have tc : finrank K (coordinateAnnihilator T)=2 := by have := coordinateAnnihilator_rank T;omega
  have dc : finrank K (coordinateAnnihilator D)=3 := by have := coordinateAnnihilator_rank D;omega
  refine ⟨z,u,D,small.trans inf_le_left,rfl,dd,sectionEq,?_⟩
  by_cases active : ∃ v∈D,u v≠0
  · have cutDim := relativeCut_dim active
    let J := (readBinary L).comp T.subtype
    have jk : J.ker=S.comap T.subtype := Submodule.ext fun x ↦ ker x x.property
    have sd := J.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,jk,←Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype,inf_eq_right.mpr sub] at sd
    have both : D ⊓ u.ker=S := (Submodule.eq_of_le_of_finrank_eq small (by omega)).symm
    have bound := mixed F D T u z hom dc tc active ⟨p,pt,zp⟩ (fun v hv x hx ↦ by
      rw [doubleLinearSection_polar sectionEq hx hv.1,show z v=0 from hv.2]
      ring)
    rw [both] at bound
    change planeHeight S*planeHeight D^2≤d*coeffHeight F*planeHeight D*planeHeight T^2 at bound
    refine Or.inl ⟨both,active,?_⟩
    apply (mul_le_mul_iff_left₀ (show 0<planeHeight D from Height.mulHeight_pos _)).mp
    calc
      _ = planeHeight S*planeHeight D^2 := by ring
      _ ≤ d*coeffHeight F*planeHeight D*planeHeight T^2 := bound
      _ ≤ max c d*coeffHeight F*planeHeight D*planeHeight T^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right c d) (Height.mulHeight_pos _).le) (Height.mulHeight_pos _).le) (sq_nonneg _)
      _ = _ := by ring
  · push Not at active
    have multiple (x) (hx : x∈T) : u x=z x*(u p/z p) := by
      have v : x-(z x/z p) • p∈D := ⟨T.sub_mem hx (T.smul_mem _ pt),by
        change z (x-(z x/z p) • p)=0
        simp [zp]⟩
      have h := active _ v
      simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
      rw [h]
      ring
    have cube (x) (hx : x∈T) : eval x F=(u p/z p)*(z x)^3 := by
      rw [sectionEq x hx,multiple x hx];ring
    have height := pure F T (u p/z p) z hom tc (div_ne_zero up zp) ⟨p,pt,zp⟩ cube
    refine Or.inr ⟨_,div_ne_zero up zp,cube,height.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c d) (Height.mulHeight_pos _).le)
      (pow_nonneg (Height.mulHeight_pos _).le _)

end DimensionGrowth.FiveSingleLine
