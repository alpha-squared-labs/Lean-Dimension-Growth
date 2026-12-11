/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilSmallRadical
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRankTwoMembers
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! On the two-dimensional normal quotient of the regular quotient count in eight effective
variables, a split rank-two polar cuts out precisely the descended tangent space at the
intersection of its factors. The residual quadric on each factor is nonzero on that space and
invariant there along the common radical. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
/-- All mixed equations of the geometric radical hold in the original
coordinates of the cubic over the ground field. -/
theorem pencilTangentRadical_ground_le (F : Poly k n) (S A : Submodule k (Vec k n))
    (desc : baseSpace A=pencilTangentRadical (geometric F) (baseSpace S)) :
    A≤pencilTangentRadical F S := by
  let ι := algebraMap k (Alg k)
  intro h hh
  have up : extendVec ι h∈baseSpace A := Submodule.subset_span ⟨h,hh,rfl⟩
  obtain ⟨inside,rad⟩ := (mem_pencilTangentRadical ..).mp (desc ▸ up)
  have ground : h∈planeFieldPoints k (baseSpace S) := inside
  refine (mem_pencilTangentRadical ..).mpr ⟨(planeFieldPoints_extension (L:=Alg k) S) ▸ ground,?_⟩
  intro x hx
  have eq := rad (extendVec ι x) (Submodule.subset_span ⟨x,hx,rfl⟩)
  have matrix : hessian (geometric F) (extendVec ι x)=(hessian F x).map ι :=
    Matrix.ext (hessianSamples_map ι F x)
  rw [matrix] at eq
  funext i
  exact ι.injective (((ι.map_mulVec (hessian F x) h i).trans (congrFun eq i)).trans ι.map_zero.symm)

/-- Every ground-field direction transverse to the tangent space has
a nonzero polar somewhere on the tangent space over the same field. -/
theorem sixActive_groundSpace_transverse {F : Poly k n} (hom : F.IsHomogeneous 3)
    (present : pencilCase F 6 sixActiveRadical) (S : Submodule k (Vec k n)) (rank : finrank k S+2=n)
    (van : ∀ x∈baseSpace S, eval x (geometric F)=0) :
    ∀ v∉S, ∃ x∈S, eval x (polar F v)≠0 := by
  let ι := algebraMap k (Alg k)
  obtain ⟨P,eff,⟨R,onto,values⟩,minimum,active⟩ := present
  let T := ((LinearMap.snd (Alg k) (Vec (Alg k) 6) (Vec (Alg k) 2)).comp R).ker
  obtain ⟨_,_,unique⟩ := P.six_activeSpace_original R onto values ((effective_baseChange F).trans eff) minimum active
  have eqT : baseSpace S=T := unique _ (by rw [baseSpace_finrank,rank]) van
  intro v off
  let t := (R (extendVec ι v)).2
  have nt : t≠0 := by
    intro zero
    have mem : extendVec ι v∈T := zero
    have down : v∈planeFieldPoints k (baseSpace S) := eqT.symm ▸ mem
    exact off ((planeFieldPoints_extension (L:=Alg k) S) ▸ down)
  by_contra! all
  have up := baseSpace_vanishesOn S (polar F v) all
  have mapPolar : geometric (polar F v)=polar (geometric F) (extendVec ι v) := by
    simp only [geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map]
    rfl
  let Q := P.matrix t
  have iso (x : Vec (Alg k) 6) : quad Q x=0 := by
    obtain ⟨y,hy⟩ := onto (x,0)
    have mem : y∈T := congrArg Prod.snd hy
    have h := up y (eqT.symm ▸ mem)
    rw [mapPolar] at h
    have id := P.model_tangentPolar (F:=geometric F) (hom.map ι) R values
      (congrArg Prod.snd hy) (extendVec ι v)
    rw [hy] at id
    exact id.symm.trans h
  have sym : Q.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have bound := isotropicSpace_radical_dimension Q sym ⊤ (fun x _ ↦ iso x)
  rw [top_inf_eq,finrank_top,finrank_fin_fun] at bound
  have dims := Q.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
  change Q.rank+finrank (Alg k) Q.mulVecLin.ker=6 at dims
  change 2*6≤6+finrank (Alg k) Q.mulVecLin.ker at bound
  have high : 3≤Q.rank := minimum t nt
  omega

/-- For a split polar of rank at least two, the common trace of its
factor hyperplanes is the tangent space. -/
theorem pencilRadical_splitTrace {F : Poly k n} (hom : F.IsHomogeneous 3)
    (S : Submodule k (Vec k n)) (size : finrank k S+2=n)
    {h : Vec k n} (rad : h∈pencilTangentRadical F S) (high : 2≤effective (polar F h))
    (a b : Vec k n) (na : a≠0) (nb : b≠0) (factor : polar F h=linForm a*linForm b) :
    (dotProductEquiv k _ a).ker ⊓ (dotProductEquiv k _ b).ker=S := by
  let J := (dotProductEquiv k _ a).ker
  let H := (dotProductEquiv k _ b).ker
  let M := quadricHessian k n (polar F h)
  have mh : M=hessian F h := cubicHessianMap_apply hom h
  have ker : S≤M.mulVecLin.ker := by
    intro x hx
    change M *ᵥ x=0
    rw [mh,cubicHessian_mul_swap hom h x]
    exact ((mem_pencilTangentRadical ..).mp rad).2 x hx
  have quad := cubicPolar_homogeneous hom h
  have dims := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
  change M.rank+finrank k M.mulVecLin.ker=n at dims
  have rk : M.rank=effective (polar F h) := quadricHessian_rank_effective quad
  have eq : S=M.mulVecLin.ker := Submodule.eq_of_le_of_finrank_le ker (by
    change finrank k M.mulVecLin.ker ≤ finrank k S
    omega)
  have into : J ⊓ H≤M.mulVecLin.ker := by
    intro x hx
    have ax : a ⬝ᵥ x=0 := hx.1
    have bx : b ⬝ᵥ x=0 := hx.2
    have value (v : Vec k n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
    change M *ᵥ x=0
    funext i
    change M i ⬝ᵥ x=0
    rw [←value,show linForm (M i)=pderiv i (polar F h) from ((quadricHessian_spec quad).2.1 i).symm,
      factor,pderiv_mul]
    simp [value,ax,bx]
  have dj : finrank k J+1=n := by simpa [J] using
    (dotProductEquiv k _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr na)
  have dh : finrank k H+1=n := by simpa [H] using
    (dotProductEquiv k _ b).finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr nb)
  have sum := Submodule.finrank_sup_add_finrank_inf_eq J H
  change finrank k (J ⊔ H : Submodule k (Vec k n))+finrank k (J ⊓ H : Submodule k (Vec k n))=
    finrank k J+finrank k H at sum
  have bound := (J ⊔ H).finrank_le.trans_eq (finrank_fin_fun k)
  change finrank k (J ⊔ H : Submodule k (Vec k n))≤n at bound
  exact Submodule.eq_of_le_of_finrank_le (into.trans eq.ge) (by
    change finrank k S≤finrank k (J ⊓ H : Submodule k (Vec k n))
    omega)

/-- Divide on one of the two hyperplanes by the equation of the
other, using an actual box point outside their common trace. -/
theorem pencilRadical_residualTrace {F : Poly k n} (hom : F.IsHomogeneous 3)
    (S A W : Submodule k (Vec k n)) (rad : A≤pencilTangentRadical F S)
    (van : ∀ x∈S, eval x F=0) (detect : ∀ v∉S, ∃ x∈S, eval x (polar F v)≠0)
    (a s : Vec k n) (trace : W ⊓ (dotProductEquiv k _ a).ker=S)
    (sw : s∈W) (off : a ⬝ᵥ s≠0) (root : eval s F=0) :
    let Q := traceResidualQuadric F a s
    (∀ x∈W, a ⬝ᵥ x≠0 → eval x F=0 → eval x Q=0) ∧
      (∃ p∈S, eval p Q≠0) ∧ ∀ x∈S, ∀ u∈A, eval (x+u) Q=eval x Q := by
  intro Q
  have ann (x : Vec k n) (hx : x∈S) : a ⬝ᵥ x=0 := (show x∈W ⊓ (dotProductEquiv k _ a).ker from trace.symm ▸ hx).2
  have base (x : Vec k n) (hx : x∈W) (az : a ⬝ᵥ x=0) : eval x F=0 := van x (trace ▸ ⟨hx,az⟩)
  refine ⟨?_,?_,?_⟩
  · intro x hx nz fx
    have eq := residual_normalEquation hom W a s sw off root base x hx
    rw [fx,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left nz
  · obtain ⟨p,hp,nonzero⟩ := detect s (fun mem ↦ off (ann s mem))
    exact ⟨p,hp,by simpa [Q,traceResidualQuadric_value,ann p hp] using mul_ne_zero off nonzero⟩
  · intro x hx u hu
    obtain ⟨us,pair⟩ := (mem_pencilTangentRadical ..).mp (rad hu)
    have grad : gradientAt F u=0 := funext ((cubicHessian_self_zero_iff hom u).mp (pair u us)).2
    have shift : gradientAt F (x+u)=gradientAt F x := by rw [cubicGradient_add hom,pair x hx,grad,add_zero,add_zero]
    simp [Q,traceResidualQuadric_value,dotProduct_add,ann x hx,ann u us,eval_polar_eq_dot_gradient,shift]

end DimensionGrowth
