import ZinbielGradings.AutDim
import ZinbielGradings.SuperFil.Toral

/-!
# The maximal tori and their normalizers in Table (g:tab:summary)

The isomorphism types of the maximal tori `T` and of `N(T)` for `NF_n`, `F_1^n`, `F_2^n`, `F_3^n`
and `NF^s_n`. The row `dim Aut` is in `AutDim`; the numbers of classes are in the files of the
corresponding sections.
-/

open Module

namespace ZinbielGradings

variable {K : Type*} [Field K] {n : ℕ}

/-- Table (g:tab:summary): for `NF_n`, `T ≅ K^*`. -/
theorem NF.torus_equiv (hn : 1 ≤ n) : Nonempty (Kˣ ≃* NF.torus K n) := by
  have hv : (NF K n).vec 1 ≠ 0 := by
    rw [(NF K n).vec_eq_e le_rfl hn]
    exact (NF K n).e.ne_zero _
  have hext : ∀ {φ ψ : (NF K n).Alg ≃ₐ[K] (NF K n).Alg} {a : K},
      (∀ k, φ ((NF K n).vec k) = a ^ k • (NF K n).vec k) →
      (∀ k, ψ ((NF K n).vec k) = a ^ k • (NF K n).vec k) → φ = ψ := fun h h' =>
    AlgEquiv.toLinearMap_injective (Table.hom_ext fun k _ _ => (h k).trans (h' k).symm)
  let f : Kˣ →* NF.torus K n :=
    { toFun := fun a => ⟨NF.t a, a, a.ne_zero, NF.t_vec a⟩
      map_one' := Subtype.ext (hext (NF.t_vec 1) fun k => by simp)
      map_mul' := fun a b => Subtype.ext (hext (NF.t_vec (a * b)) fun k => by
        change NF.t a (NF.t b _) = _
        rw [NF.t_vec, map_smul, NF.t_vec, smul_smul, Units.val_mul, mul_pow, mul_comm]) }
  refine ⟨MulEquiv.ofBijective f ⟨fun a b h => ?_, ?_⟩⟩
  · have h1 : (NF.t a : (NF K n).Alg ≃ₐ[K] (NF K n).Alg) = NF.t b := congrArg Subtype.val h
    have h2 := NF.t_vec (K := K) (n := n) a 1
    rw [h1, NF.t_vec] at h2
    exact Units.ext (by simpa using (smul_left_injective K hv h2).symm)
  · rintro ⟨φ, a, ha, h⟩
    exact ⟨Units.mk0 a ha, Subtype.ext (hext (NF.t_vec _) h)⟩

/-- Table (g:tab:summary): for `NF^s_n`, `T ≅ K^*`. -/
theorem NFs.torus_equiv (hn : 1 ≤ n) : Nonempty (Kˣ ≃* NFs.torus K n) := by
  have hv : (NFs K n).vec 1 ≠ 0 := by
    rw [(NFs K n).vec_eq_e le_rfl hn]
    exact (NFs K n).e.ne_zero _
  have hext : ∀ {φ ψ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg} {a : K},
      (∀ k, φ ((NFs K n).vec k) = a ^ k • (NFs K n).vec k) →
      (∀ k, ψ ((NFs K n).vec k) = a ^ k • (NFs K n).vec k) → φ = ψ := fun h h' =>
    AlgEquiv.toLinearMap_injective (Table.hom_ext fun k _ _ => (h k).trans (h' k).symm)
  let f : Kˣ →* NFs.torus K n :=
    { toFun := fun a => ⟨NFs.t a, a, a.ne_zero, NFs.t_vec a⟩
      map_one' := Subtype.ext (hext (NFs.t_vec 1) fun k => by simp)
      map_mul' := fun a b => Subtype.ext (hext (NFs.t_vec (a * b)) fun k => by
        change NFs.t a (NFs.t b _) = _
        rw [NFs.t_vec, map_smul, NFs.t_vec, smul_smul, Units.val_mul, mul_pow, mul_comm]) }
  refine ⟨MulEquiv.ofBijective f ⟨fun a b h => ?_, ?_⟩⟩
  · have h1 : (NFs.t a : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg) = NFs.t b := congrArg Subtype.val h
    have h2 := NFs.t_vec (K := K) (n := n) a 1
    rw [h1, NFs.t_vec] at h2
    exact Units.ext (by simpa using (smul_left_injective K hv h2).symm)
  · rintro ⟨φ, a, ha, h⟩
    exact ⟨Units.mk0 a ha, Subtype.ext (hext (NFs.t_vec _) h)⟩

/-- The group `{t_{a,b} | (a, b) ∈ R}` is isomorphic to `R`. -/
theorem Fil.diagSub_equiv {β γ : K} (hn : 4 ≤ n) {R : Subgroup (Kˣ × Kˣ)}
    (hR : ∀ p ∈ R, ∃ φ : (Fil K n β γ).Alg ≃ₐ[K] (Fil K n β γ).Alg,
      IsDiag φ (p.1 : K) (p.2 : K)) : Nonempty (R ≃* diagSub n β γ R) := by
  choose t ht using fun p : R => hR p.1 p.2
  have key : ∀ {φ ψ : (Fil K n β γ).Alg ≃ₐ[K] (Fil K n β γ).Alg} {a b : K}, IsDiag φ a b →
      IsDiag ψ a b → φ = ψ := fun h h' =>
    AlgEquiv.toLinearMap_injective (Table.hom_ext fun k hk hkn =>
      (h.apply_vec hk hkn).trans (h'.apply_vec hk hkn).symm)
  let f : R →* diagSub n β γ R :=
    { toFun := fun p => ⟨t p, p.1, p.2, ht p⟩
      map_one' := Subtype.ext (key (ht 1) ⟨fun k _ _ => by simp, by simp⟩)
      map_mul' := fun p q => Subtype.ext (key (ht (p * q)) (by
        simpa using (ht p).mul (ht q))) }
  refine ⟨MulEquiv.ofBijective f ⟨fun p q h => ?_, ?_⟩⟩
  · have h1 : t p = t q := congrArg Subtype.val h
    have h2 := (ht p).unique hn (h1 ▸ ht q)
    exact Subtype.ext (Prod.ext (Units.ext h2.1) (Units.ext h2.2))
  · rintro ⟨φ, p, hp, h2⟩
    exact ⟨⟨p, hp⟩, Subtype.ext (key (ht ⟨p, hp⟩) h2)⟩

variable [CharZero K]

/-- Table (g:tab:summary): for `F_1^n`, `T ≅ (K^*)²`. -/
theorem F1.torus_equiv (hn : 4 ≤ n) : Nonempty (Kˣ × Kˣ ≃* F1.torus K n) := by
  obtain ⟨e⟩ := Fil.diagSub_equiv (β := 0) (γ := 0) (R := (⊤ : Subgroup (Kˣ × Kˣ))) hn
    fun p _ => F1.exists_t hn p.1.ne_zero p.2.ne_zero
  exact ⟨Subgroup.topEquiv.symm.trans e⟩

omit [CharZero K] in
theorem range_equiv (m : ℕ) :
    Nonempty (Kˣ ≃* ((MonoidHom.id Kˣ).prod (powMonoidHom m) : Kˣ →* Kˣ × Kˣ).range) :=
  ⟨MonoidHom.ofInjective fun _ _ h => congrArg Prod.fst h⟩

/-- Table (g:tab:summary): for `F_2^n`, `T ≅ K^*`. -/
theorem F2.torus_equiv (hn : 4 ≤ n) : Nonempty (Kˣ ≃* F2.torus K n) := by
  obtain ⟨e⟩ := range_equiv (K := K) (n - 2)
  obtain ⟨e'⟩ := Fil.diagSub_equiv (β := 1) (γ := 0) hn
    (R := ((MonoidHom.id Kˣ).prod (powMonoidHom (n - 2))).range) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨φ, h⟩ := F2.exists_t hn a.ne_zero
      exact ⟨φ, by simpa using h⟩)
  exact ⟨e.trans e'⟩

/-- Table (g:tab:summary): for `F_3^{2m}`, `T ≅ K^*`. -/
theorem F3.torusEven_equiv {m : ℕ} (hm : 2 ≤ m) : Nonempty (Kˣ ≃* F3.torusEven K m) := by
  obtain ⟨e⟩ := SFil.Case.nonempty_curve_equiv (K := K) (u := 2) (v := 2 * m - 1)
    ((Nat.coprime_two_left).2 ⟨m - 1, by omega⟩)
  obtain ⟨e'⟩ := Fil.diagSub_equiv (β := 0) (γ := 1) (n := 2 * m) (by omega)
    (R := SFil.Case.curve K 2 (2 * m - 1)) (by
      rintro _ ⟨a, rfl⟩
      refine F3.exists_t (by omega) (Units.ne_zero _) ?_
      simp only [MonoidHom.prod_apply, powMonoidHom_apply, Units.val_pow_eq_pow_val]
      rw [← pow_mul, ← pow_mul, mul_comm])
  exact ⟨e.symm.trans e'⟩

/-- Table (g:tab:summary): for `F_3^{2m+1}`, `T ≅ K^*`. -/
theorem F3.torusOdd_equiv {m : ℕ} (hm : 2 ≤ m) : Nonempty (Kˣ ≃* F3.torusOdd K m) := by
  obtain ⟨e⟩ := range_equiv (K := K) m
  obtain ⟨e'⟩ := Fil.diagSub_equiv (β := 0) (γ := 1) (n := 2 * m + 1) (by omega)
    (R := ((MonoidHom.id Kˣ).prod (powMonoidHom m)).range) (by
      rintro _ ⟨a, rfl⟩
      refine F3.exists_t (by omega) (Units.ne_zero _) ?_
      simp only [MonoidHom.prod_apply, powMonoidHom_apply, Units.val_pow_eq_pow_val,
        MonoidHom.id_apply]
      rw [← pow_mul, Nat.add_sub_cancel, mul_comm])
  exact ⟨e.trans e'⟩

omit [CharZero K] in
theorem Fil.D_equiv {β γ : K} {R : Subgroup (Kˣ × Kˣ)} (hD : D K n β γ = diagSub n β γ R)
    {N : Subgroup ((Fil K n β γ).Alg ≃ₐ[K] (Fil K n β γ).Alg)} (hN : N = D K n β γ)
    {X : Type*} [Mul X] (e : R ≃* diagSub n β γ R) (e' : R ≃* X) : Nonempty (N ≃* X) :=
  ⟨(MulEquiv.subgroupCongr (hN.trans hD)).trans (e.symm.trans e')⟩

/-- Table (g:tab:summary): for `F_3^{2m+1}`, `N(T) ≅ T × ℤ_2`. -/
theorem F3.normalizer_torusOdd_equiv {m : ℕ} (hm : 2 ≤ m) :
    Nonempty (Subgroup.normalizer
      (F3.torusOdd K m : Set ((F3 K (2 * m + 1)).Alg ≃ₐ[K] (F3 K (2 * m + 1)).Alg)) ≃*
        F3.torusOdd K m × Multiplicative (ZMod 2)) := by
  have hR : ∀ p : Kˣ × Kˣ, p ∈ SFil.Case.relSub K (2 * m + 1) .D ↔ p.2 ^ 2 = p.1 ^ (2 * m) :=
    fun _ => Iff.rfl
  obtain ⟨e1⟩ := SFil.Case.equiv_half hR
  obtain ⟨e2⟩ := Fil.diagSub_equiv (β := 0) (γ := 1) (n := 2 * m + 1) (by omega)
    (R := SFil.Case.relSub K (2 * m + 1) .D) fun p hp =>
      F3.exists_t (by omega) p.1.ne_zero (by
        have := congrArg Units.val ((hR p).1 hp)
        simpa using this)
  obtain ⟨e3⟩ := F3.torusOdd_equiv (K := K) hm
  have hD : Fil.D K (2 * m + 1) 0 1 =
      Fil.diagSub (2 * m + 1) 0 1 (SFil.Case.relSub K (2 * m + 1) .D) :=
    Fil.D_eq_diagSub (by omega) Fil.isF3 fun a b h => (hR (a, b)).2 (Units.ext (by
      simpa using F3.rel_iff.1 h))
  exact Fil.D_equiv (β := 0) (γ := 1) hD (F3.normalizer_torusOdd hm).1 e2
    (e1.trans (e3.prodCongr (MulEquiv.refl _)))

end ZinbielGradings
