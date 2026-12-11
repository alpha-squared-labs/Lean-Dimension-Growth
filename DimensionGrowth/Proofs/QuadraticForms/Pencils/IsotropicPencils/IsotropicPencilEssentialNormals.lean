/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilBaseLine
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilHighRoots
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalBaseDivisors
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import Mathlib.RingTheory.Nullstellensatz

/-! A common vertex on the marked normal base line would enlarge the
isotropic four-space to a five-space for some member of the pencil. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k]

private theorem Pencil.four_ge_isotropicDimension (P : Pencil k 6) (minimum : P.minRank 3)
    (t : Vec k 2) (ne : t≠0) (W : Submodule k (Vec k 6)) (isotropic : ∀ x∈W,quad (P.matrix t) x=0) :
    finrank k W≤4 := by
  have lower := isotropicSpace_radical_dimension (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) W isotropic
  have le := Submodule.finrank_mono (inf_le_right : W ⊓ (P.matrix t).mulVecLin.ker≤(P.matrix t).mulVecLin.ker)
  have sum := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at sum
  have arith {w a u r : ℕ} (dim : 2*w≤6+a) (incl : a≤u) (nk : r+u=6) (rank : 3≤r) : w≤4 := by omega
  exact arith lower le sum (minimum t ne)

private theorem Pencil.isotropicParameter (P : Pencil k 6) (y : Vec k 6) :
    ∃ t : Vec k 2,t≠0 ∧ quad (P.matrix t) y=0 := by
  let f := quad P.M₀ y
  let g := quad P.M₁ y
  have eq (t : Vec k 2) : quad (P.matrix t) y=t 0*f+t 1*g := by
    change y ⬝ᵥ (t 0 • P.M₀+t 1 • P.M₁)*ᵥy=t 0*(y ⬝ᵥ P.M₀*ᵥy)+t 1*(y ⬝ᵥ P.M₁*ᵥy)
    rw [add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul]; rfl
  by_cases zero : f=0
  · exact ⟨![1,0],fun h ↦ one_ne_zero (congrFun h 0),by rw [eq]; simp [zero]⟩
  · exact ⟨![-g,f],fun h ↦ zero (congrFun h 1),by rw [eq]; simp; ring⟩

/-- A residual base line on which the common vertex of the four normal
quadrics is trivial. -/
@[expose] def NormalForms.hasMarkedPencilBase {E : Type} [Field E] (M : NormalForms E 4 4) : Prop :=
  ∃ U : Submodule E (Vec E 4),finrank E U=2 ∧
    (∀ x∈U,M.mapValue x=0 ∧ eval x M.residual=0) ∧ (∀ p∈U,(∀ i,p∈vertex (M.outputs i)) → p=0)

/-- The marked two-plane in the quaternary normal coordinates intersects
the common vertex of the outputs only at zero. -/
theorem Pencil.normalFrame_baseEssential {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (P : Pencil k 6) (minimum : P.minRank 3)
    (R : Vec k 8 →ₗ[k] Vec k 6 × Vec k 2) (J : (Vec k 6 × Vec k 2) →ₗ[k] Vec k 8)
    (M : NormalForms k 4 4) (L : Vec k 8 →ₗ[k] Vec k 4 × Vec k 4) (U : Submodule k (Vec k 4))
    (right : ∀ z,R (J z)=z)
    (frame : ∀ z,eval z F=quad (P.matrix (R z).2) (R z).1+
      dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (base : ∀ w,(L (J (w,0))).2∈U) (two : finrank k U=2) :
    ∀ p∈U,(∀ i,p∈vertex (M.outputs i)) → p=0 := by
  let N := ((LinearMap.snd k (Vec k 4) (Vec k 4)).comp L).comp
    (J.comp (LinearMap.inl k (Vec k 6) (Vec k 2)))
  have contains : N.range≤U := by rintro _ ⟨w,rfl⟩; exact base w
  have upper := (Submodule.finrank_mono contains).trans_eq two
  have dim := N.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dim
  have pair (t : Vec k 2) (y w : Vec k 6) (vert : ∀ i,N y∈vertex (M.outputs i)) (hw : w∈N.ker) :
      y ⬝ᵥ (P.matrix t)*ᵥw=0 := by
    let D : Poly k 4 →ₗ[k] Poly k 4 := ∑ j,N y j • (pderiv j).toLinearMap
    have deriv (G : Poly k 4) : D G=polar G (N y) := by simp [D,polar]
    have zero (a : Vec k 4) : polar (∑ i,a i • M.outputs i) (N y)=0 := by
      rw [←deriv,map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul,deriv,show polar (M.outputs i) (N y)=0 from vert i,smul_zero]
    let z := J (0,t)
    have mixed := normalModel_mixedPair hom M L values z (J (w,0)) (J (y,0)) (show N w=0 from hw)
    have read := P.tangentLift_pair hom R frame J right z y w
    rw [show R z=(0,t) from right _] at read
    change _=eval (L z).2 (polar (∑ i,(L (J (w,0))).1 i • M.outputs i) (N y)) at mixed
    rw [zero,map_zero] at mixed
    exact (mul_eq_zero.mp (read.symm.trans mixed)).resolve_left (by norm_num)
  have null (t) (w) (hw : w∈N.ker) : quad (P.matrix t) w=0 := pair t w w (fun i ↦ by
    change polar (M.outputs i) (N w)=0
    rw [show N w=0 from hw]; simp [polar]) hw
  let t₀ : Vec k 2 := ![1,0]
  have small := P.four_ge_isotropicDimension minimum t₀ (fun h ↦ one_ne_zero (congrFun h 0)) N.ker (null t₀)
  have dims {u v : ℕ} (h : u+v=6) (a : u≤2) (b : v≤4) : u=2 ∧ v=4 := by omega
  obtain ⟨rank,four⟩ := dims dim upper small
  have full := Submodule.eq_of_le_of_finrank_le contains (two.trans rank.symm).le
  intro p hp vert
  obtain ⟨y,hy⟩ : p∈N.range := full ▸ hp
  by_contra nz
  have outside : y∉N.ker := fun h ↦ nz (hy.symm.trans h)
  obtain ⟨t,ne,on⟩ := P.isotropicParameter y
  let A := P.matrix t
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  let W := N.ker ⊔ k ∙ y
  have bigger : N.ker<W := lt_of_le_of_ne le_sup_left fun eq ↦ outside
    (eq ▸ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y) : y∈W))
  have high : 4<finrank k W := four ▸ Submodule.finrank_lt_finrank_of_lt bigger
  apply (Nat.not_lt_of_ge (P.four_ge_isotropicDimension minimum t ne W ?_)) high
  intro v hv
  obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have cross : y ⬝ᵥ A*ᵥw=0 := pair t y w (hy ▸ vert) hw
  change (w+c • y) ⬝ᵥ A*ᵥ(w+c • y)=0
  rw [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,sym.dotProduct_mulVec_comm (x:=w) (y:=y),cross,
    show y ⬝ᵥ A*ᵥy=0 from on,show w ⬝ᵥ A*ᵥw=0 from null t w hw]
  simp

/-- A marked normal base line containing no nonzero common vertex
forces the entire output system to be essential when its Jacobian
has rank at most three. -/
theorem quaternaryBaseLine_essential [IsAlgClosed k] (M : NormalForms k 4 4)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : ∀ x∈U,M.mapValue x=0)
    (inside : ∀ p∈U,(∀ i,p∈vertex (M.outputs i)) → p=0) (low : ∀ z,(jacobian M.outputs z).rank≤3) :
    ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0 := by
  intro p vert
  by_cases mem : p∈U
  · exact inside p mem vert
  let W := U ⊔ k ∙ p
  have bigger : U<W := lt_of_le_of_ne le_sup_left fun eq ↦ mem
    (eq ▸ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p) : p∈W))
  have van (i) (w) (hw : w∈W) : eval w (M.outputs i)=0 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact (eval_add_vertex _ (vert i) u c).trans (congrFun (base u hu) i)
  have proper : W≠⊤ := fun eq ↦ M.independent.ne_zero 0 (MvPolynomial.funext fun x ↦
    (van 0 x (eq ▸ trivial)).trans (map_zero _).symm)
  have lower : 2<finrank k W := two ▸ Submodule.finrank_lt_finrank_of_lt bigger
  have upper := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,finrank_fin_fun] at upper
  have size : finrank k W=3 := by omega
  obtain ⟨D,_,prime,_,locus⟩ := hyperplaneFactor (n:=3) W size (M.outputs 0) (van 0)
  let I := Ideal.span {D}
  have pr : I.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  have eq : zeroLocus k I=(W : Set _) := by
    rw [locus,show I=Ideal.span {D} from rfl,zeroLocus_span]
    ext z; simp [aeval_eq_eval]
  have divides (i) : D∣M.outputs i := by
    have belongs : M.outputs i∈vanishingIdeal k (zeroLocus k I) := by rw [eq]; exact van i
    rw [vanishingIdeal_zeroLocus_eq_radical,pr.radical] at belongs
    exact Ideal.mem_span_singleton.mp belongs
  exact (prime.not_isUnit (quaternaryQuadrics_noCommonDivisor M (by decide) low D divides)).elim

end DimensionGrowth
