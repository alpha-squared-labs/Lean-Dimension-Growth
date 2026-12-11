/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFiveBinaryOutputs
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.RepeatedBoundaryDimension
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A single nonzero square output determines the whole reduced
singular locus of the original hyperplane section. If there were a
further singular point, all of the kernel hyperplane of the square
would be singular and the boundary cubic would have a double factor. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
/-- The tangential derivatives vanish at every point of the span
of a normal flag, for every direction in its normal hyperplane. -/
theorem normalFlag_sectionTangents {F : Poly k n} {A S H : Submodule k (Vec k n)} {r : ℕ}
    (flag : normalFlag F A S H r) {s w : Vec k n} (hs : s∈S) (hw : w∈H) : eval s (polar F w)=0 := by
  obtain ⟨_,_,_,y,Q,_,_,hyper,grad,_,_⟩ := flag
  rw [eval_polar_eq_dot_gradient]
  change w ⬝ᵥ gradientAt F s=0
  rw [show gradientAt F s=quad Q s • y from funext (grad _ hs),dotProduct_smul,smul_eq_mul,dotProduct_comm w y,
    show y ⬝ᵥ w=0 from (Set.ext_iff.mp hyper w).mp hw,mul_zero]

omit [CharZero k] in
private theorem cubic_selfPolar {F : Poly k n} (hom : F.IsHomogeneous 3) (u : Vec k n) :
    eval u (polar F u)=3*eval u F := by
  rw [eval_polar_eq_dot_gradient]
  simpa only [dot,gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
    using congrArg (eval u) hom.sum_X_mul_pderiv

omit [CharZero k] in
/-- If the tangent derivatives vanish on a codimension-one subspace
of the section, the restricted cubic has a repeated linear factor.
The quotient linear form is computed from one transverse point p. -/
theorem cubic_sectionDoubleFactor_of_odd [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3) (H : Submodule k (Vec k n))
    (f : Vec k n →ₗ[k] k) (p : Vec k n) (ph : p∈H) (fp : f p=1)
    (van : ∀ x∈H ⊓ f.ker, ∀ w∈H, eval x (polar F w)=0) :
    ∃ L : Poly k n, L.IsHomogeneous 1 ∧ ∀ x∈H, eval x F=(f x)^2*eval x L := by
  let g := dotProductEquiv k (Fin n) (gradientAt F p)
  let l := g + (eval p F-g p) • f
  have value (z : Vec k n) : eval p (polar F z)=g z :=
    (eval_polar_eq_dot_gradient ..).trans (dotProduct_comm ..)
  refine ⟨functionalPolynomial l,functionalPolynomial_hom _,?_⟩
  intro x hx
  let c := f x
  let z := x-c • p
  have zh : z∈H := H.sub_mem hx (H.smul_mem _ ph)
  have fz : f z=0 := by simp [z,c,fp]
  have tz : z∈H ⊓ f.ker := ⟨zh,fz⟩
  have root : eval z F=0 := (mul_eq_zero.mp ((cubic_selfPolar hom z).symm.trans (van z tz z zh))).resolve_left (NeZero.ne (3:k))
  have sum : z+c • p=x := sub_add_cancel ..
  have w := cubic_add_polars hom z (c • p)
  rw [sum,root,hom.eval_smul,van z tz _ (H.smul_mem _ ph),(cubicPolar_homogeneous hom z).eval_smul,value,zero_add,add_zero] at w
  have gz : g z=g x-c*g p := by simp [z]
  rw [w,gz,eval_functionalPolynomial]
  change c^3*eval p F+c^2*(g x-c*g p)=c^2*(g x+(eval p F-g p)*c)
  ring

theorem cubic_sectionDoubleFactor {F : Poly k n} (hom : F.IsHomogeneous 3) (H : Submodule k (Vec k n))
    (f : Vec k n →ₗ[k] k) (p : Vec k n) (ph : p∈H) (fp : f p=1)
    (van : ∀ x∈H ⊓ f.ker, ∀ w∈H, eval x (polar F w)=0) :
    ∃ L : Poly k n, L.IsHomogeneous 1 ∧ ∀ x∈H, eval x F=(f x)^2*eval x L :=
  cubic_sectionDoubleFactor_of_odd hom H f p ph fp van

omit [CharZero k] in
/-- Polarizing a square output kills every mixed term that uses a
direction in the kernel of its defining form. -/
theorem squareOutput_cross_of_odd [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3) (H : Submodule k (Vec k n))
    (f : Vec k n →ₗ[k] k) (s : Vec k n) (a : k) (square : ∀ w∈H, eval w (polar F s)=(f w)^2*a)
    {z : Vec k n} (zh : z∈H) (fz : f z=0) {w : Vec k n} (wh : w∈H) :
    w ⬝ᵥ hessian F s *ᵥ z=0 := by
  let M := hessian F s
  have diag (u : Vec k n) (uh : u∈H) : u ⬝ᵥ M *ᵥ u = 2*((f u)^2*a) := by
    change u ⬝ᵥ hessian F s *ᵥ u=_
    rw [← cubicHessianMap_apply hom,← square u uh]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom s)).2.2 u
  have eq := diag (w+z) (H.add_mem wh zh)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,(hessian_isSymm F s).dotProduct_mulVec_comm (x:=z) (y:=w),
    diag w wh,diag z zh,map_add,fz,add_zero] at eq
  change w ⬝ᵥ M *ᵥ z=0
  apply (mul_right_inj' (NeZero.ne (2:k))).mp
  linear_combination eq

theorem squareOutput_cross {F : Poly k n} (hom : F.IsHomogeneous 3) (H : Submodule k (Vec k n))
    (f : Vec k n →ₗ[k] k) (s : Vec k n) (a : k) (square : ∀ w∈H, eval w (polar F s)=(f w)^2*a)
    {z : Vec k n} (zh : z∈H) (fz : f z=0) {w : Vec k n} (wh : w∈H) :
    w ⬝ᵥ hessian F s *ᵥ z=0 :=
  squareOutput_cross_of_odd hom H f s a square zh fz wh

/-- The singular points of the cubic section are precisely S in the
single nonzero square case. The result uses the original ambient
cubic and keeps arbitrary vertex dimension. -/
theorem squareOutput_reducedSingularSpan_of_odd {K : Type} [Field K] [NeZero (2:Alg K)] [NeZero (3:Alg K)] {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) {A S H : Submodule (Alg K) (Vec (Alg K) n)} {r : ℕ}
    (flag : normalFlag (geometric F) A S H r) (width : finrank (Alg K) S+2=finrank (Alg K) H)
    (f : Vec (Alg K) n →ₗ[Alg K] Alg K) (p : Vec (Alg K) n) (ph : p∈H) (fp : f p=1)
    (square : ∀ s∈S, ∀ z∈H, eval z (polar (geometric F) s)=(f z)^2*eval p (polar (geometric F) s))
    (active : ∃ s∈S, eval p (polar (geometric F) s)≠0) :
    (S : Set (Vec (Alg K) n)) = {x | x∈H ∧ ∀ w∈H, eval x (polar (geometric F) w)=0} := by
  let G := geometric F
  have cubic : G.IsHomogeneous 3 := hom.map _
  obtain ⟨a,ha,nonzero⟩ := active
  have fzero {z : Vec (Alg K) n} (zh : z∈H) (van : eval z (polar G a)=0) : f z=0 :=
    (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp ((square a ha z zh).symm.trans van)).resolve_right nonzero)
  let T := H ⊓ f.ker
  have sT : S≤T := fun s hs ↦ ⟨flag.2.1 hs,fzero (flag.2.1 hs) (normalFlag_sectionTangents flag hs (flag.2.1 ha))⟩
  have nf : f.comp H.subtype ≠ 0 := fun zero ↦ one_ne_zero (fp.symm.trans (DFunLike.congr_fun zero (⟨p,ph⟩ : H)))
  have dimT := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [LinearMap.ker_comp,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at dimT
  change finrank (Alg K) T+1=finrank (Alg K) H at dimT
  ext x
  constructor
  · exact fun hx ↦ ⟨flag.2.1 hx,fun w hw ↦ normalFlag_sectionTangents flag hx hw⟩
  rintro ⟨xh,null⟩
  have inT : x∈T := ⟨xh,fzero xh (null a (flag.2.1 ha))⟩
  by_contra off
  have span : S ⊔ (Alg K) ∙ x=T := Submodule.eq_of_le_of_finrank_eq
    (sup_le sT ((Submodule.span_singleton_le_iff_mem ..).mpr inT)) ((Submodule.finrank_sup_span_singleton off).trans (by omega))
  have all (z : Vec (Alg K) n) (hz : z∈T) (w : Vec (Alg K) n) (hw : w∈H) : eval z (polar G w)=0 := by
    obtain ⟨s,hs,v,hv,rfl⟩ := Submodule.mem_sup.mp (show z∈S ⊔ (Alg K) ∙ x from span ▸ hz)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have tx : c • x∈T := T.smul_mem c inT
    have cross := squareOutput_cross_of_odd cubic H f s _ (square s hs) tx.1 tx.2 hw
    have xzero : eval (c • x) (polar G w)=0 := by rw [(cubicPolar_homogeneous cubic w).eval_smul,null w hw,mul_zero]
    have szero := normalFlag_sectionTangents flag hs hw
    rw [eval_polar_eq_dot_gradient] at xzero szero ⊢
    change w ⬝ᵥ gradientAt G (s+c • x)=0
    rw [cubicGradient_add cubic,dotProduct_add,dotProduct_add,show w ⬝ᵥ gradientAt G s=0 from szero,
      show w ⬝ᵥ gradientAt G (c • x)=0 from xzero,cross,zero_add,add_zero]
  obtain ⟨L,hL,values⟩ := cubic_sectionDoubleFactor_of_odd cubic H f p ph fp all
  obtain ⟨_,_,_,y,_,ny,_,hyper,_,_,_⟩ := flag
  have lin (v z : Vec (Alg K) n) : eval z (linForm v)=v ⬝ᵥ z := by simp [linForm,dotProduct]
  have nz : linForm y≠0 := by
    intro eq; apply ny; funext i
    simpa [linForm,Pi.single_apply] using congrArg (eval (Pi.single i (1:Alg K))) eq
  apply codimThree_noSquaredLinearFactor hom cod (linForm y) (functionalPolynomial f) L
    (IsHomogeneous.sum _ _ 1 fun i _ ↦ (isHomogeneous_X (Alg K) i).C_mul _) nz (functionalPolynomial_hom _) hL
  intro z yz
  rw [eval_functionalPolynomial]
  exact values z ((Set.ext_iff.mp hyper z).mpr ((lin _ _).symm.trans yz))

theorem squareOutput_reducedSingularSpan {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) {A S H : Submodule (Alg K) (Vec (Alg K) n)} {r : ℕ}
    (flag : normalFlag (geometric F) A S H r) (width : finrank (Alg K) S+2=finrank (Alg K) H)
    (f : Vec (Alg K) n →ₗ[Alg K] Alg K) (p : Vec (Alg K) n) (ph : p∈H) (fp : f p=1)
    (square : ∀ s∈S, ∀ z∈H, eval z (polar (geometric F) s)=(f z)^2*eval p (polar (geometric F) s))
    (active : ∃ s∈S, eval p (polar (geometric F) s)≠0) :
    (S : Set (Vec (Alg K) n)) = {x | x∈H ∧ ∀ w∈H, eval x (polar (geometric F) w)=0} :=
  squareOutput_reducedSingularSpan_of_odd hom cod flag width f p ph fp square active

end DimensionGrowth
