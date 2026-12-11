/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalCentre
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank

/-! Projective summation over all live normalized directions of the
radical zero cone, with an arbitrary weight on the original grid. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k]

theorem zeroLevel_iff_lift (M : Mat k 6) (sym : M.IsSymm) (B : Fin 6 → Poly k 3) (t : Vec k 3) :
    quadricRadicalZeroLevel M B t ↔ quadricZeroCentreOutputs B t∈M.mulVecLin.range := by
  rw [show quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ ∃ b,M*ᵥb=quadricZeroCentreOutputs B t from Iff.rfl,
    ←endpointQuadratic_compatibility_iff M sym]
  constructor
  · intro z b hb
    exact (dotProduct_comm ..).trans ((quadricRadicalOutput_eval M B ⟨b,hb⟩ t).symm.trans (z ⟨b,hb⟩))
  · intro z c
    exact (quadricRadicalOutput_eval M B c t).trans ((dotProduct_comm ..).trans (z c.val c.property))

theorem coneDirections [Fintype k] (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (g : Vec k 3 → ℂ) (live : ∀ t,g t≠0 → t 0≠0 ∧ quadricZeroCentreOutputs B t∈M.mulVecLin.range)
    (K : ℝ) (nn : 0≤K) (ray : ∀ q : Vec k 3,q 0=1 → quadricZeroCentreOutputs B q∈M.mulVecLin.range →
      ‖∑ u : k,g (u • q)‖≤K) : ‖∑ t : Vec k 3,g t‖≤4*residueSize k*K := by
  let Z := quadricRadicalZeroLevel M B
  let _ := Fintype.ofFinite (Point k 3)
  let G := univ.filter fun γ : Point k 3 ↦ γ.rep 0≠0 ∧ Z γ.rep
  have zero : g 0=0 := not_ne_iff.mp fun nz ↦ (live 0 nz).1 rfl
  have homogeneous (c : M.mulVecLin.ker) := quadricRadicalOutput_homogeneous M B bh _ ⟨c,rfl⟩
  have cone (t : Vec k 3) (s : k) (h : Z t) : Z (s • t) := by
    intro c;rw [(homogeneous c).eval_smul,h c,mul_zero]
  have on (t : Vec k 3) (nz : t≠0) (hit : g t≠0) : Projectivization.mk k t nz∈G := by
    obtain ⟨mask,comp⟩ := live t hit
    obtain ⟨s,eq⟩ := Projectivization.exists_smul_eq_mk_rep k t nz
    change (s:k) • t=(Projectivization.mk k t nz).rep at eq
    exact mem_filter.mpr ⟨mem_univ _,eq ▸ And.intro (mul_ne_zero s.ne_zero mask)
      (cone t s ((zeroLevel_iff_lift M sym B t).mpr comp))⟩
  have byRay (γ : Point k 3) (inG : γ∈G) : ‖∑ t : k,if t=0 then 0 else g (t • γ.rep)‖≤K := by
    obtain ⟨ng,z⟩ := (mem_filter.mp inG).2
    let q := (γ.rep 0)⁻¹ • γ.rep
    have first : q 0=1 := inv_mul_cancel₀ ng
    have bounds := ray q first ((zeroLevel_iff_lift M sym B q).mp (cone _ _ z))
    have swap (t : k) : (if t=0 then 0 else g (t • γ.rep))=g ((t*γ.rep 0) • q) := by
      rw [show (t*γ.rep 0) • q=t • γ.rep from by simp [q,smul_smul,ng]]
      by_cases nz : t=0 <;> simp [nz,zero]
    simp_rw [swap]
    exact (congrArg norm (Equiv.sum_comp (Equiv.mulRight₀ (γ.rep 0) ng) (fun u ↦ g (u • q)))).le.trans bounds
  let V := (quadricRadicalOutputMap M B).range
  have rk := quadricRadicalOutput_finrank M B ess
  obtain ⟨P,⟨c,eq⟩,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show V≠⊥ from fun h ↦ by change finrank k V+M.rank=6 at rk;rw [h,finrank_bot,rank] at rk;omega)
  have cnt := ternaryQuadric_rayCount P (eq ▸ homogeneous c) nz G (fun γ hg ↦ eq ▸ (mem_filter.mp hg).2.2 c)
  have card : (G.card:ℝ)≤4*residueSize k := by change _≤4*(Fintype.card k:ℝ);exact_mod_cast cnt
  exact (finiteProjective_raySum_bound g G zero on _ byRay).trans (mul_le_mul_of_nonneg_right card nn)

end DimensionGrowth.NineRankFour
