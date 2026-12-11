/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroTwistRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroTrace
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The base and twist coordinates for the nonzero-centre polynomial family
are a permutation of the original displacement and dual frame. The signed
even Gauss factor has absolute value one. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem headAppend {k : Type} {m n : ℕ} (x : Vec k m) (y : Vec k n) :
    front (Fin.append x y)=x := funext (Fin.append_left x y)
private theorem tailAppend {k : Type} {m n : ℕ} (x : Vec k m) (y : Vec k n) :
    back (Fin.append x y)=y := funext (Fin.append_right x y)

/-- Coordinates are ordered as (p,v,hᵤ,ℓᵤ,c,ℓnormal) in the joint support
of `Claim.topDegreeTwists`. The exceptional locus keeps its codimension in the original pair. -/
theorem planeBase_nonzeroParameters {k : Type} [Field k] {n t d : ℕ}
    (e : Vec k n ≃ₗ[k] (Vec k t × Vec k (t+d))) :
    ∃ L : Vec k (n+n) ≃ₗ[k] Vec k (((t+t)+(d+d))+(t+t)), ∀ h w : Vec k n,
      L (Fin.append h w) =
        Fin.append (Fin.append (Fin.append (front (n:=d) (e h).2) (normalCovector e w))
          (Fin.append (back (m:=t) (e h).2) (back (m:=t) (tangentCovector e w))))
          (Fin.append (e h).1 (front (n:=d) (tangentCovector e w))) := by
  let V := Vec k t
  let W := Vec k d
  let unpackLeft := (splitEndpointCoordinates k (t+d) t).trans
    ((splitEndpointCoordinates k t d).prodCongr (LinearEquiv.refl k V))
  let unpackRight := (splitEndpointCoordinates k t (t+d)).trans
    ((LinearEquiv.refl k V).prodCongr (splitEndpointCoordinates k t d))
  let unpack := (splitEndpointCoordinates k ((t+d)+t) (t+(t+d))).trans (unpackLeft.prodCongr unpackRight)
  let perm : (((V × W) × V) × (V × (V × W))) ≃ₗ[k] (((V × V) × (W × W)) × (V × V)) :=
    { toFun x := (((x.1.1.1,x.1.2),(x.1.1.2,x.2.2.2)),(x.2.1,x.2.2.1))
      invFun y := (((y.1.1.1,y.1.2.1),y.1.1.2),(y.2.1,(y.2.2,y.1.2.2)))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let vv := (splitEndpointCoordinates k t t).symm
  let ww := (splitEndpointCoordinates k d d).symm
  let paired := (vv.prodCongr ww).trans (splitEndpointCoordinates k (t+t) (d+d)).symm
  let pack := (paired.prodCongr vv).trans (splitEndpointCoordinates k ((t+t)+(d+d)) (t+t)).symm
  let L := (((normalPair_twistFrame e).trans unpack).trans perm).trans pack
  refine ⟨L,?_⟩
  intro h w
  rw [show L (Fin.append h w)=pack (perm (unpack ((normalPair_twistFrame e) (Fin.append h w)))) from rfl,
    normalPair_twistFrame_apply,headAppend,tailAppend]
  have split {r s : ℕ} (x : Vec k r) (y : Vec k s) :
      (splitEndpointCoordinates k r s) (Fin.append x y)=(x,y) :=
    (splitEndpointCoordinates k r s).apply_symm_apply (x,y)
  simp only [unpack,unpackLeft,unpackRight,LinearEquiv.trans_apply,split,LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  rfl

/-- The `q²` Gaussian factor and the coefficient multiplier in the original coordinates turn the
two `Claim.topDegreeTwists` rows into `(7/2,0)` and `(4,2)`. -/
theorem planeBase_nonzeroOriginalRows {k : Type} [Field k] [Fintype k] {n m d a b : ℕ}
    (F : Poly k n) (G : Mat k d) (C : Poly k (m+1))
    (e : Vec k n ≃ₗ[k] (Vec k (m+1) × Vec k ((m+1)+d)))
    (sym : G.IsSymm) (unit : IsUnit G) (even : d=2*a) (width : m+a=3)
    (block : ∀ c x u,eval (e.symm (c,Fin.append x u)) F=
      dot c (x 0 • x)+x 0/2*quad G u+eval x C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (R : Vec k ((((m+1)+(m+1))+(d+d))+((m+1)+(m+1))) → ℂ) (A : ℝ)
    (estimate : rows R [(3/2,0),(2,2)] b A)
    (repr : ∀ (p v c l : Vec k (m+1)) (du lu : Vec k d),
      R (Fin.append (Fin.append (Fin.append p v) (Fin.append du lu)) (Fin.append c l)) =
        ∑ b : k,∑ r : k,∑ x : Vec k (m+1),if planeBase_nonzeroKeep p v x b r then
          ψ (planeBase_nonzeroResidual G C p du lu x b r+dot c (r • ((x+p) 0 • (x+p)))+dot l x) else 0) :
    let Y := fun z : Vec k n ↦ front (n:=d) (e z).2 0
    rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | Y x≠0}
      (fun h x b r ↦ b*r*(b+r)≠0 ∧ b*Y x+r*Y (x+h)≠0) (front z) (back z)) [(7/2,0),(4,2)] ((n+n)+b) A := by
  intro Y
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let U (v) := (q^2:ℝ) * R v
  have scaled : rows U [(7/2,0),(4,2)] b A := by
    obtain ⟨S,geometry,cover⟩ := estimate
    let prev (a : ℝ × ℕ) : ℝ × ℕ := (a.1-2,a.2)
    refine ⟨S ∘ prev,?_,?_⟩
    · intro a ha
      have good : prev a∈([(3/2,0),(2,2)] : List (ℝ × ℕ)) := by
        rcases (show a=(7/2,0) ∨ a=(4,2) by simpa using ha) with rfl|rfl <;> norm_num [prev]
      exact geometry _ good
    intro v
    obtain ⟨a,ha,hs,h⟩ := cover v
    have good : (a.1+2,a.2)∈([(7/2,0),(4,2)] : List (ℝ × ℕ)) := by
      rcases (show a=(3/2,0) ∨ a=(2,2) by simpa using ha) with rfl|rfl <;> norm_num
    refine ⟨(a.1+2,a.2),good,by simpa [prev] using hs,?_⟩
    rw [show U v=((q^2:ℝ):ℂ)*R v from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ q^2*(A*q^a.1) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = A*q^(a.1+2) := by rw [Real.rpow_add qp,Real.rpow_two];ring
  obtain ⟨L,coord⟩ := planeBase_nonzeroParameters e
  apply rows_linearPullback_of_norm_le L.toLinearMap L.surjective scaled
  intro z
  let h : Vec k n := front z
  let w : Vec k n := back z
  have join : Fin.append h w=z := Fin.append_castAdd_natAdd
  have read := coord h w
  rw [join] at read
  have raw := planeBase_nonzeroTrace F G C e sym unit even block ψ nt odd h w
  have charSign : ‖(quadraticChar k ((-1)^a*G.det):ℂ)‖=1 := by
    have nz : (-1:k)^a*G.det≠0 := mul_ne_zero (pow_ne_zero _ (by simp)) (G.isUnit_iff_isUnit_det.mp unit).ne_zero
    rcases sq_eq_one_iff.mp (quadraticChar_sq_one nz) with pos|neg
    · simp [pos]
    · simp [neg]
  change ‖scalarPiece ψ F {x | Y x≠0} (fun _ x b r ↦ b*r*(b+r)≠0 ∧ b*Y x+r*Y (x+h)≠0) h w‖ ≤ ‖U (L z)‖
  dsimp only [Y]
  rw [raw,read,show ∀ v,U v=((q^2:ℝ):ℂ)*R v from fun _ ↦ rfl,repr]
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_natCast,charSign,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg qp.le]
  apply le_of_eq
  congr 1
  change q⁻¹^2*q^(m+1)*q^a=q^2
  rw [mul_assoc,←pow_add,show m+1+a=4 by omega]
  field_simp

end DimensionGrowth
