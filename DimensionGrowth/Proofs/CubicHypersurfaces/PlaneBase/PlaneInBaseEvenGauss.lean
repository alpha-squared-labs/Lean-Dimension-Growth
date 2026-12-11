/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseResidueBlock
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConicCharacter

/-! The complementary u-variables of the original `Claim.planeInBase` presentation have
even dimension. Their signed Gauss factor is independent of both scalars
and both marked endpoint values on the nonzero-centre open. -/
public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {d a : ℕ}

private theorem planeBase_evenShift (G : Mat k d) (sym : G.IsSymm) (unit : IsUnit G) (even : d=2*a)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (s : k) (ns : s≠0) (v : Vec k d) (z : k) :
    (∑ x : Vec k d,ψ (s*quad G x+2*dot v x+z))=
      (quadraticChar k ((-1)^a*G.det):ℂ)*(Fintype.card k:ℂ)^a*ψ (z-quad G⁻¹ v/s) := by
  let u := G⁻¹ *ᵥ v
  have unitDet : IsUnit G.det := G.isUnit_iff_isUnit_det.mp unit
  have lin : G *ᵥ u=v := by
    change G *ᵥ G⁻¹ *ᵥ v=v
    rw [mulVec_mulVec,G.mul_nonsing_inv unitDet,one_mulVec]
  have pair (x : Vec k d) : dot u (G *ᵥ x)=dot v x :=
    sym.dotProduct_mulVec_comm.trans ((congrArg (x ⬝ᵥ ·) lin).trans (dotProduct_comm x v))
  have dual : quad G u=quad G⁻¹ v := by change u ⬝ᵥ G *ᵥ u=v ⬝ᵥ u;rw [lin,dotProduct_comm]
  have shifted (x : Vec k d) : s*quad G x+2*dot v x+z=s*quad G (s⁻¹ • u+x)+(z-quad G⁻¹ v/s) := by
    rw [Pencil.quad_expand G sym,pair,dual]
    field_simp
    ring
  simp_rw [shifted,ψ.map_add_eq_mul,←Finset.sum_mul]
  rw [show (∑ x : Vec k d,ψ (s*quad G (s⁻¹ • u+x)))=∑ x : Vec k d,ψ (s*quad G x) from
    Equiv.sum_comp (Equiv.addLeft (s⁻¹ • u)) (fun x : Vec k d ↦ ψ (s*quad G x)),quadraticGauss_rankScaling ψ nt odd G sym s ns,
    show G.rank=2*a from (show G.rank=d by simpa using G.rank_of_isUnit unit).trans even,pow_mul,
    show (quadraticChar k s:ℂ)^2=1 by exact_mod_cast quadraticChar_sq_one ns,one_pow,one_mul,
    SixRegularPencil.evenGauss even ψ nt odd G sym (isUnit_iff_ne_zero.mp unitDet)]

/-- The u-part of the actual two-endpoint phase with displacement h and
dual frequency l. Its completed phase depends on the centre inverse and
the u-parameters; it is independent of the coefficient displacement and
of the marked normal frequencies used as endpoint twists. -/
theorem planeBase_nonzeroCentreGauss (G : Mat k d) (sym : G.IsSymm) (unit : IsUnit G) (even : d=2*a)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (b r y p : k) (h l : Vec k d) (z : k)
    (nonzero : b*y+r*(y+p)≠0) :
    let s := (b*y+r*(y+p))/2
    let v := (2:k)⁻¹ • (l+(r*(y+p)) • (G *ᵥ h))
    (∑ x : Vec k d,ψ (b*y/2*quad G x+r*(y+p)/2*quad G (x+h)+dot l x+z))=
      (quadraticChar k ((-1)^a*G.det):ℂ)*(Fintype.card k:ℂ)^a*
        ψ (z+r*(y+p)/2*quad G h-quad G⁻¹ v/s) := by
  intro s v
  have two : (2:k)≠0 := Ring.two_ne_zero odd
  have expansion (x : Vec k d) : quad G (x+h)=quad G x+2*dot (G *ᵥ h) x+quad G h := by
    have q := Pencil.quad_expand G sym h x 1
    rw [one_smul,add_comm h x,one_pow,one_mul,mul_one] at q
    change _=quad G x+2*((G *ᵥ h) ⬝ᵥ x)+quad G h
    rw [q,show dot h (G *ᵥ x)=(G *ᵥ h) ⬝ᵥ x from sym.dotProduct_mulVec_comm.trans (dotProduct_comm ..)]
    ring
  have cross (x) : 2*dot v x=dot l x+r*(y+p)*dot (G *ᵥ h) x := by
    change 2*(((2:k)⁻¹ • (l+_ • (G *ᵥ h))) ⬝ᵥ x)=_
    rw [smul_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ two,one_mul]
    rfl
  have write (x : Vec k d) : b*y/2*quad G x+r*(y+p)/2*quad G (x+h)+dot l x+z=
      s*quad G x+2*dot v x+(z+r*(y+p)/2*quad G h) := by
    rw [expansion,cross]
    dsimp only [s]
    field_simp
    ring
  simp_rw [write]
  exact planeBase_evenShift G sym unit even ψ nt odd s (div_ne_zero nonzero two) v _

end DimensionGrowth
