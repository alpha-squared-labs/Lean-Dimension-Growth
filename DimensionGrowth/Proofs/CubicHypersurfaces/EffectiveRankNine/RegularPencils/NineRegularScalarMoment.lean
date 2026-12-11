/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.TwoOutputMoment
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The fixed regular scalar pair of the nine-variable fourth-moment argument, with its two original endpoint
masks, expressed in the nine frequencies of the fourth moment. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Translating by the scalar barycentre cancels the quadratic mixed term.
The surviving linear twist is the original gradient at the displacement. -/
theorem cubicRegularPair_centre [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k n} (hom : F.IsHomogeneous 3) (x h w : Vec k n) (σ ρ : k) :
    let U := σ*ρ*(1-ρ)
    ((1-ρ)*σ)*eval (x-ρ • h) F+(ρ*σ)*eval (x+(1-ρ) • h) F+dot w (x-ρ • h) =
      σ*eval x F+dot (w+U • gradientAt F h) x+(U*(1-2*ρ)*eval h F-ρ*dot w h) := by
  intro U
  have line (t : k) : eval (x+t • h) F = eval x F+t^3*eval h F+
      t*(h ⬝ᵥ gradientAt F x)+t^2*(gradientAt F h ⬝ᵥ x) := by
    rw [cubicResidue_addPolars hom,hom.eval_smul,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,
      cubicGradient_smul hom]
    change _ + ((t • h) ⬝ᵥ gradientAt F x)+x ⬝ᵥ (t^2 • gradientAt F h)=_
    rw [smul_dotProduct,dotProduct_smul,dotProduct_comm x]
    rfl
  have first : eval (x-ρ • h) F=eval (x+(-ρ) • h) F := by rw [neg_smul,sub_eq_add_neg]
  rw [first,line,line]
  change _ + w ⬝ᵥ (x-ρ • h) = _ + (w+U • gradientAt F h) ⬝ᵥ x + _
  rw [dotProduct_sub,dotProduct_smul,add_dotProduct,smul_dotProduct]
  change _+ (dot w x-ρ*dot w h) = _+(dot w x+U*(_ ⬝ᵥ x))+_
  dsimp only [U,dot]
  ring

variable [Fintype k]

/-- The common even-rank Gauss factor is independent of the nonzero leading
scalar, with either Witt class of the given six-dimensional quadratic form. -/
theorem nineTangent_completeSquare (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0) (a : k) (nz : a≠0) (v : Vec k 6) (z : k) :
    (∑ x : Vec k 6, ψ (a*quad A x+2*dot v x+z)) =
      (∑ x : Vec k 6, ψ (quad A x))*ψ (z-quad A⁻¹ v/a) := by
  classical
  let u := A⁻¹ *ᵥ v
  have linear : A *ᵥ u=v := by
    rw [show u=A⁻¹ *ᵥ v from rfl,mulVec_mulVec,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr det),one_mulVec]
  have pairing (x : Vec k 6) : dot u (A *ᵥ x)=dot v x :=
    sym.dotProduct_mulVec_comm.trans ((congrArg (x ⬝ᵥ ·) linear).trans (dotProduct_comm x v))
  have dual : quad A u=quad A⁻¹ v := by
    change u ⬝ᵥ A *ᵥ u=v ⬝ᵥ u
    rw [linear,dotProduct_comm]
  have shifted (x : Vec k 6) : a*quad A x+2*dot v x+z =
      a*quad A (a⁻¹ • u+x)+(z-quad A⁻¹ v/a) := by
    rw [Pencil.quad_expand A sym,pairing,dual]
    field_simp
    ring
  have rank : A.rank=6 := by
    simpa using A.rank_of_isUnit ((A.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr det))
  have sq : (quadraticChar k a:ℂ)^2=1 := by exact_mod_cast quadraticChar_sq_one nz
  have six : (quadraticChar k a:ℂ)^6=1 := by rw [show 6=2*3 by decide,pow_mul,sq,one_pow]
  calc
    _ = (∑ x : Vec k 6,ψ (a*quad A (a⁻¹ • u+x)))*ψ (z-quad A⁻¹ v/a) := by
      simp only [shifted,AddChar.map_add_eq_mul,Finset.sum_mul]
    _ = (∑ x : Vec k 6,ψ (a*quad A x))*ψ (z-quad A⁻¹ v/a) := congrArg (·*_)
      (Equiv.sum_comp (Equiv.addLeft (a⁻¹ • u)) (fun x : Vec k 6 ↦ ψ (a*quad A x)))
    _ = _ := by rw [quadraticGauss_rankScaling ψ nt odd A sym a nz,rank,six,one_mul]

/-- One scalar pair before summing the scalars, including both Fourier
normalizations. The displacements and covectors are in the original nine
coordinates. -/
def nineRegularScalarPair (ψ : AddChar k ℂ) (F : Poly k (6+3)) (h w : Vec k (6+3)) (σ ρ : k) : ℂ :=
  let Y (x : Vec k (6+3)) := back (m:=6) x 0
  (Fintype.card k:ℂ)⁻¹^2 * phaseSum ψ {x | Y x≠0 ∧ Y (x+h)≠0 ∧ Y (x+ρ • h)≠0}
    (fun x ↦ ((1-ρ)*σ)*eval x F+(ρ*σ)*eval (x+h) F+dot w x)

/-- Picking the scalar pair inside the existing two-endpoint transform gives
the normalized original-coordinate sum with the regular-centre condition. -/
theorem nineRegularScalarPair_scalarPiece (ψ : AddChar k ℂ) (F : Poly k (6+3))
    (h w : Vec k (6+3)) (σ ρ : k) :
    scalarPiece ψ F {x | back (m:=6) x 0≠0}
      (fun _ x a r ↦ a=(1-ρ)*σ ∧ r=ρ*σ ∧ back (m:=6) (x+ρ • h) 0≠0) h w =
      nineRegularScalarPair ψ F h w σ ρ := by
  classical
  let term (a r : k) := phaseSum ψ
    {x : Vec k (6+3) | appendMask {x | back (m:=6) x 0≠0} h x ∧
      (a=(1-ρ)*σ ∧ r=ρ*σ ∧ back (m:=6) (x+ρ • h) 0≠0)}
    (fun x ↦ a*eval x F+r*eval (x+h) F+dot w x)
  let S := phaseSum ψ {x : Vec k (6+3) | back (m:=6) x 0≠0 ∧ back (m:=6) (x+h) 0≠0 ∧
      back (m:=6) (x+ρ • h) 0≠0}
    (fun x ↦ ((1-ρ)*σ)*eval x F+(ρ*σ)*eval (x+h) F+dot w x)
  have pick (a r : k) : term a r=if a=(1-ρ)*σ then (if r=ρ*σ then S else 0) else 0 := by
    by_cases ha : a=(1-ρ)*σ
    · subst a
      by_cases hr : r=ρ*σ
      · subst r
        simp [term,S,phaseSum,appendMask,and_assoc]
      · simp [term,hr,phaseSum]
    · simp [term,ha,phaseSum]
  change (Fintype.card k:ℂ)⁻¹^2*(∑ a : k,∑ r : k,term a r)=(Fintype.card k:ℂ)⁻¹^2*S
  simp_rw [pick]
  simp [Finset.sum_ite_irrel]

/-- The three deletions and the constant twist after changing variables in
the original scalar-pair sum. -/
theorem nineRegularScalarPair_centred [NeZero (2:k)] [NeZero (3:k)]
    (ψ : AddChar k ℂ) {F : Poly k (6+3)} (hom : F.IsHomogeneous 3) (h w : Vec k (6+3)) (σ ρ : k) :
    let U := σ*ρ*(1-ρ)
    let D := U*(1-2*ρ)*eval h F-ρ*dot w h
    nineRegularScalarPair ψ F h w σ ρ =
      (Fintype.card k:ℂ)⁻¹^2*ψ D*
      phaseSum ψ {x | momentMask ρ (back (m:=6) h 0) (back (m:=6) x)}
        (fun x ↦ σ*eval x F+dot (w+U • gradientAt F h) x) := by
  intro U D
  unfold nineRegularScalarPair phaseSum
  rw [mul_assoc]
  apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*z)
  rw [←Equiv.sum_comp (Equiv.subRight (ρ • h)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have plus : x-ρ • h+h=x+(1-ρ) • h := by rw [sub_smul,one_smul]; abel
  have mask : (back (m:=6) (x-ρ • h) 0≠0 ∧ back (m:=6) (x-ρ • h+h) 0≠0 ∧
      back (m:=6) (x-ρ • h+ρ • h) 0≠0) ↔ momentMask ρ (back (m:=6) h 0) (back (m:=6) x) := by
    rw [plus,sub_add_cancel]
    change (_-ρ*_≠0 ∧ _+(1-ρ)*_≠0 ∧ _≠0) ↔ _*_ * _≠0
    simp only [ne_eq,mul_eq_zero,not_or]
    tauto
  simp only [Equiv.subRight_apply,Set.mem_ofPred_eq]
  by_cases on : momentMask ρ (back (m:=6) h 0) (back (m:=6) x)
  · rw [ite_eq_left (mask.mpr on),ite_eq_left on,plus,cubicRegularPair_centre hom,AddChar.map_add_eq_mul,mul_comm]
  · rw [ite_eq_right (fun hm ↦ on (mask.mp hm)),ite_eq_right on,mul_zero]

/-- Six completed squares give precisely the rational inverse phase in the
actual three normal coordinates. The two frequency changes are invertible
over the residue field. -/
theorem nineRegularScalarPair_formula [NeZero (2:k)] [NeZero (3:k)]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (6+3)} (hom : F.IsHomogeneous 3)
    (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0) (b : Fin 6 → Poly k 2) (c : Poly k 3)
    (model : ∀ x t, eval (Fin.append x t) F=
      t 0*quad A x+2*dot (fun i ↦ eval ![t 1,t 2] (b i)) x+eval t c)
    (h w : Vec k (6+3)) (σ ρ : k) (hs : σ≠0) :
    let U := σ*ρ*(1-ρ)
    let f := w+U • gradientAt F h
    let D := U*(1-2*ρ)*eval h F-ρ*dot w h
    nineRegularScalarPair ψ F h w σ ρ =
      (Fintype.card k:ℂ)⁻¹^2*ψ D*(∑ x : Vec k 6, ψ (quad A x))*
      inverseSum ψ A⁻¹ b c σ ρ (back (m:=6) h 0) ((2:k)⁻¹ • front (n:=3) f) (back (m:=6) f) := by
  intro U f D
  classical
  rw [nineRegularScalarPair_centred ψ hom]
  conv_rhs => rw [mul_assoc]
  apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*ψ D*z)
  let p := back (m:=6) h 0
  let v := (2:k)⁻¹ • front (n:=3) f
  let l := back (m:=6) f
  let g := ∑ x : Vec k 6, ψ (quad A x)
  unfold inverseSum phaseSum
  rw [←(Fin.appendEquiv (α:=k) 6 3).sum_comp,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have append (x : Vec k 6) : (Fin.appendEquiv (α:=k) 6 3) (x,t)=Fin.append x t := rfl
  have tail (x : Vec k 6) : back (m:=6) (Fin.append x t)=t := funext fun i ↦ Fin.append_right ..
  have dual (x : Vec k 6) : dot f (Fin.append x t)=2*dot v x+dot l t := by
    change (∑ i,f i*Fin.append x t i)=2*((2:k)⁻¹ • front (n:=3) f) ⬝ᵥ x+dot l t
    rw [Fin.sum_univ_add,smul_dotProduct,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (NeZero.ne (2:k)),one_mul]
    simp [dotProduct,dot,front,l,back,-Fin.natAdd_eq_addNat]
  change (∑ x : Vec k 6,ite (_ ∈ _) _ 0) = g*(if momentMask ρ p t then _ else 0)
  simp only [append,Set.mem_ofPred_eq,tail]
  by_cases on : momentMask ρ p t
  · have on' : momentMask ρ (back (m:=6) h 0) t := on
    simp only [on,on',ite_true]
    let B : Vec k 6 := fun i ↦ eval ![t 1,t 2] (b i)
    let u := σ • B+v
    have reg : σ*t 0≠0 := mul_ne_zero hs (fun z ↦ on (by simp [z]))
    have per (x : Vec k 6) : σ*eval (Fin.append x t) F+dot f (Fin.append x t)=
        (σ*t 0)*quad A x+2*dot u x+(σ*eval t c+dot l t) := by
      rw [model,dual]
      change _= (σ*t 0)*quad A x+2*((σ • B+v) ⬝ᵥ x)+_
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
      change σ*(t 0*quad A x+2*dot B x+eval t c)+(2*dot v x+dot l t)=
        (σ*t 0)*quad A x+2*(σ*dot B x+dot v x)+(σ*eval t c+dot l t)
      ring
    change (∑ x : Vec k 6,ψ (σ*eval (Fin.append x t) F+dot f (Fin.append x t)))=_
    simp_rw [per]
    exact nineTangent_completeSquare ψ nt odd A sym det _ reg u _
  · have off : ¬momentMask ρ (back (m:=6) h 0) t := on
    simp [on,off]

/-- The regular pair, with the original two scalar normalizations, has
fourth moment at most 19 Q^19 in all nine original covectors. This applies
over each finite field in characteristic greater than three, in particular
with a trace-induced character on any finite extension. -/
theorem nineRegularScalarPair_fourthMoment [NeZero (2:k)] [NeZero (3:k)]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (6+3)} (hom : F.IsHomogeneous 3)
    (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0) (b : Fin 6 → Poly k 2) (c : Poly k 3)
    (model : ∀ x t, eval (Fin.append x t) F=
      t 0*quad A x+2*dot (fun i ↦ eval ![t 1,t 2] (b i)) x+eval t c)
    (hb : ∀ i, (b i).IsHomogeneous 2) (rank : 2≤finrank k (Submodule.span k (Set.range b)))
    (h : Vec k (6+3)) (σ ρ : k) (hs : σ≠0) :
    ∑ w : Vec k (6+3), ‖nineRegularScalarPair ψ F h w σ ρ‖^4 ≤ 19*residueSize k^19 := by
  classical
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let shift := (σ*ρ*(1-ρ)) • gradientAt F h
  let T (v : Vec k 6) (l : Vec k 3) := ‖inverseSum ψ A⁻¹ b c σ ρ (back (m:=6) h 0) v l‖^4
  let S (z : Vec k (6+3)) := T ((2:k)⁻¹ • front (n:=3) z) (back (m:=6) z)
  have gsize : ‖∑ x : Vec k 6,ψ (quad A x)‖=q^3 := by
    have gauss := nonsingularScaledQuadratic_norm ψ nt odd A sym
      (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det)) 1 one_ne_zero 0
    simpa [phaseSum,dot,show (6:ℝ)/2=(3:ℕ) by norm_num,Real.rpow_natCast,q] using gauss
  have val (w : Vec k (6+3)) : ‖nineRegularScalarPair ψ F h w σ ρ‖^4=q^4*S (w+shift) := by
    rw [nineRegularScalarPair_formula ψ nt odd hom A sym det b c model h w σ ρ hs]
    simp only [norm_mul,norm_inv,norm_pow,Complex.norm_natCast,AddChar.norm_apply,mul_one,gsize]
    change (q⁻¹^2*q^3*_)^4=q^4*_ ^4
    rw [show q⁻¹^2*q^3=q by field_simp [qp.ne'],mul_pow]
  have reindex : ∑ w, S (w+shift)=∑ v,∑ l,T v l := by
    have translated : ∑ w, S (w+shift)=∑ w,S w := Equiv.sum_comp (Equiv.addRight shift) S
    rw [translated,←(Fin.appendEquiv (α:=k) 6 3).sum_comp,Fintype.sum_prod_type]
    let e : Vec k 6 ≃ₗ[k] Vec k 6 := LinearEquiv.smulOfUnit (Units.mk0 (2:k)⁻¹ (inv_ne_zero (NeZero.ne (2:k))))
    have app (x : Vec k 6) (l : Vec k 3) : S ((Fin.appendEquiv (α:=k) 6 3) (x,l))=T (e x) l := by
      have top : front (n:=3) (Fin.append x l)=x := funext fun i ↦ Fin.append_left ..
      have bot : back (m:=6) (Fin.append x l)=l := funext fun i ↦ Fin.append_right ..
      change T (_ • front (n:=3) (Fin.append x l)) (back (m:=6) (Fin.append x l))=_
      rw [top,bot]
      rfl
    simp_rw [app]
    exact Equiv.sum_comp e.toEquiv (fun x ↦ ∑ l,T x l)
  have bound := twoOutputMoment_baseField inverseDifference ψ A⁻¹ b c σ ρ (back (m:=6) h 0)
    odd nt hs sym.inv (isUnit_iff_ne_zero.mp (A.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr det)))
    hb (binaryMomentRows_rank b hb rank)
  calc
    _ = q^4*(∑ v,∑ l,T v l) := by simp_rw [val]; rw [←Finset.mul_sum,reindex]
    _ ≤ q^4*(19*q^15) := mul_le_mul_of_nonneg_left bound (pow_nonneg qp.le _)
    _ = _ := by change q^4*(19*q^15)=19*q^19; ring

end DimensionGrowth
