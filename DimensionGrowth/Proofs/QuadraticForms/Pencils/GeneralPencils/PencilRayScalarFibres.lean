/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRankRows

/-! The affine scalar fibre after testing the tangent frequency against
the radical. Its direction and base point are read in the original coordinates. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset Submodule
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {m : ℕ}

/-- Tangent frequencies compatible with some multiple of the quadratic twist. -/
def rayFrequencySpace (P : Pencil k m) (q : Vec k 2) : Submodule k (Vec k m) :=
  (P.matrix q).mulVecLin.range ⊔ k ∙ (fun i ↦ eval q (P.b i))

theorem rayFrequencySpace_finrank (P : Pencil k m) (q : Vec k 2) :
    Module.finrank k (rayFrequencySpace P q) =
      if radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))=0 then (P.matrix q).rank else (P.matrix q).rank+1 := by
  let A := P.matrix q
  let b := fun i ↦ eval q (P.b i)
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  change Module.finrank k (A.mulVecLin.range ⊔ k ∙ b : Submodule k (Vec k m))=if radicalRestriction A b=0 then _ else _
  rw [radicalRestriction_zero_iff A sym]
  split_ifs with inside
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr inside),finrank_range_mulVecLin]
  · have one := Submodule.finrank_sup_span_singleton inside
    simpa only [finrank_range_mulVecLin] using one

variable [Fintype k]

theorem fixedRay_mem_frequencySpace (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (m+2)) (P : Pencil k m) (model : ∀ x u,eval (Fin.append x u) F=
      quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (u : k) (live : fixedRaySum ψ F P q h w u≠0) :
    front (n:=2) w+u • front (n:=2) (gradientAt F h) ∈ rayFrequencySpace P q := by
  let A := P.matrix q
  let b := fun i ↦ eval q (P.b i)
  let v := front (n:=2) (w+u • gradientAt F h)
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  by_contra out
  apply live
  unfold fixedRaySum
  apply sum_eq_zero; intro r _
  apply sum_eq_zero; intro t _
  split_ifs
  · apply mul_eq_zero_of_right
    by_contra active
    let c := u/(r*(1-r))*t^2
    have comp := rayTangent_compatible ψ nt odd P model q (u/(r*(1-r))) t v _ active
    change c • radicalRestriction A b+radicalRestriction A v=0 at comp
    rw [←map_smul,←map_add] at comp
    have mem := (radicalRestriction_zero_iff A sym _).mp comp
    have cb : c • b ∈ rayFrequencySpace P q := mem_sup_right (smul_mem _ c (mem_span_singleton_self b))
    have both : c • b+v ∈ rayFrequencySpace P q := mem_sup_left mem
    exact out (show v∈rayFrequencySpace P q by simpa using (rayFrequencySpace P q).sub_mem both cb)
  · rfl

omit [Fintype k] in
private theorem scalar_unique (W : Submodule k (Vec k m)) (v d : Vec k m) (out : d∉W)
    {u a : k} (hu : v+u • d∈W) (ha : v+a • d∈W) : u=a := by
  by_contra different
  have mem := W.sub_mem hu ha
  have diff : (u-a) • d∈W := by simpa [sub_smul,add_sub_add_left_eq_sub] using mem
  exact out ((W.smul_mem_iff (sub_ne_zero.mpr different)).mp diff)

/-- When the displacement tangent gradient lies outside the compatible
frequency subspace, at most one original scalar can survive. -/
theorem rayPiece_oneScalar_eq [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (nq : q≠0) (h w : Vec k (m+2))
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P q) :
    rayPiece ψ F P q h w=0 ∨ ∃ u≠0, fixedRaySum ψ F P q h w u≠0 ∧
      rayPiece ψ F P q h w=(Fintype.card k:ℂ)⁻¹^2*fixedRaySum ψ F P q h w u := by
  rw [rayPiece_eq_fixed ψ F hom P q nq h w]
  let T (u : k) : ℂ := if u=0 then 0 else fixedRaySum ψ F P q h w u
  by_cases any : ∃ u,T u≠0
  · obtain ⟨u,hu⟩ := any
    have live (a : k) (ha : T a≠0) : a≠0 ∧ fixedRaySum ψ F P q h w a≠0 := by
      by_cases az : a=0
      · simp [T,az] at ha
      · exact ⟨az,by simpa [T,az] using ha⟩
    have au := live u hu
    have hit (a : k) (ha : T a≠0) := fixedRay_mem_frequencySpace ψ nt odd F P model q h w a (live a ha).2
    have one : ∑ a,T a=T u := sum_eq_single u (fun a _ ne ↦ by
      by_contra ha; exact ne (scalar_unique _ _ _ out (hit a ha) (hit u hu))) (by simp)
    right
    exact ⟨u,au.1,au.2,congrArg (_ * ·) (one.trans (ite_eq_right au.1))⟩
  · left
    have dead : ∀ u,T u=0 := fun u ↦ not_ne_iff.mp (fun alive ↦ any ⟨u,alive⟩)
    change _*∑ u,T u=0
    simp only [dead,sum_const_zero,mul_zero]

/-- When the displacement tangent gradient lies outside the compatible
frequency subspace, at most one original scalar can survive. -/
theorem rayPiece_oneScalar [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (nq : q≠0) (h w : Vec k (m+2))
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P q) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    ‖rayPiece ψ F P q h w‖≤G ∧ (radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))≠0 →
      ‖rayPiece ψ F P q h w‖≤2*G/Q) := by
  intro Q G
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have nG : 0≤G := Real.rpow_nonneg pos.le _
  rcases rayPiece_oneScalar_eq ψ nt odd F hom P model q nq h w out with zero | ⟨u,nu,_,one⟩
  · rw [zero,norm_zero]; exact ⟨nG,fun _ ↦ by positivity⟩
  rw [one,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have count := fixedRay_countBound ψ nt odd F P model q h w nu
  constructor
  · apply (mul_le_mul_of_nonneg_left count.1 (sq_nonneg _)).trans_eq
    change Q⁻¹^2*(Q*(Q*G))=G
    field_simp
  · intro nb
    apply (mul_le_mul_of_nonneg_left (count.2 nb) (sq_nonneg _)).trans_eq
    change Q⁻¹^2*(Q*(2*G))=2*G/Q
    field_simp

theorem rayPiece_oneScalar_oddBound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (reg : P.regular) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (nq : q≠0) (h w : Vec k (m+2))
    (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0) (parity : Odd (P.matrix q).rank)
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P q) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    ‖rayPiece ψ F P q h w‖≤G*((2*m+6:ℕ)+3*Real.sqrt Q)/Q := by
  intro Q G
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have nG : 0≤G := Real.rpow_nonneg pos.le _
  rcases rayPiece_oneScalar_eq ψ nt odd F hom P model q nq h w out with zero | ⟨u,nu,_,one⟩
  · rw [zero,norm_zero]; positivity
  rw [one,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (fixedRay_oddBound ψ nt odd F P reg model q h w apart parity nu) (sq_nonneg _)).trans_eq
  change Q⁻¹^2*(Q*(G*((2*m+6:ℕ)+3*Real.sqrt Q)))=_
  field_simp

end DimensionGrowth.Pencil
