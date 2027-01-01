# Uma direção regularizada por extensão de Hankel

Base do trabalho: CSA #111, #120 e #124. A motivação vem da direção crítica do GoN #41 e da atualização na última coordenada do GoN #316. A implementação trabalha diretamente em coordenadas de Hankel. Não é necessário importar as branches abertas do GoN.

## Resultado formal

Em [NativeRidgeReturnBudget.lean](../CarrySelfAdjointOperator/NativeRidgeReturnBudget.lean), `ridgeReturnBudget_iff_canonicalHankelPair_posDef` prova a equivalência entre o orçamento abaixo e a positividade definida de todos os prefixos das duas torres canônicas. O resultado é um critério. Falta provar o orçamento a partir da fonte.

Fixe o setor s = 0 ou 1, a ordem anterior n ≥ 0 e r > 0. Escreva H para a matriz de tamanho n+1 com entradas h(s+i+j), D para o prefixo anterior e b para a coluna de acoplamento. Use a direção real

    v = (−(D+rI)⁻¹ b, 1).

A entrada física x é `ridgeParityInput` aplicada a v, de dimensão 2(n+1). O setor escolhido recebe o vetor real e o outro recebe zero no mapa de paridade existente. O limite é o da síntese original, com todos os cruzamentos. A condição `HasNativeRidgeReturnBudget` pede, para cada escolha fixa de s, n e r, que em índices radiais k arbitrariamente grandes valha

    ‖Retorno(k,x)‖² ≤ ‖Incidente(k,x)‖² + 2 r (v · v).

O quantificador Lean é `∃ᶠ k in atTop`. Em naturais isso significa que todo limiar admite algum k acima ou igual a ele. Os índices podem depender de s, n e r. A condição não exige uma estimativa simultânea em todos os vetores, nem a mesma subsequência para regularizações distintas. O termo v · v é a soma real dos quadrados das coordenadas, não o quadrado da norma suprema de uma função em Lean.

## Demonstração e normalização

1. `ridgeParity_energy` dá E(x) = 4 vᵀHv pelo split canônico. O #124 dá a convergência do excesso de retorno para −E(x)/2. A desigualdade em índices arbitrariamente grandes força vᵀHv + r(v · v) ≥ 0. Daí o fator 2 no orçamento.
2. Em [RidgeHankelProbe.lean](../CarrySelfAdjointOperator/RidgeHankelProbe.lean), `hankel_psd_of_ridge_tests` trabalha com qualquer sequência real. Suponha D semidefinida positiva. D+rI é definida positiva, logo o inverso usado no teste existe. As primeiras n coordenadas de (H+rI)v são zero. Todo y admite a decomposição y=w+t v com w de última coordenada zero. A forma regularizada separa-se em wᵀ(H+rI)w e t² vᵀ(H+rI)v. A primeira parcela é controlada pela hipótese de indução e a segunda pelo teste. A passagem r↓0 ocorre com y fixo e dispensa convergência de v. Isso inclui n=0 e prefixos singulares.
3. Após obter PSD em toda ordem, usa-se a não recorrência harmônica do #120 no critério do #111. O resultado vale nos dois deslocamentos. Não se assume infinitude de zeros reais positivos.
4. Reciprocamente, a positividade definida torna E(x) estritamente positiva pois v termina em 1. O excesso de retorno é então eventualmente negativo, o que implica a condição mais fraca formulada acima.

## Escopo e próximos testes

O critério não dá margem uniforme. Não se deve trocar o limite radial com o da regularização, congelar uma direção móvel ou descartar termos mistos da síntese. Uma próxima estimativa pode explorar a leitura centro–pernas do CSA #118, desde que se confira a normalização antes de substituir o termo de retorno. A regularização é feita na Hankel. Sob uma congruência por T o termo rI vira rTTᵀ, portanto uma regularização identidade na matriz de Bézout em geral produziria outra direção.

## Reprodução

Na raiz do CSA, com as dependências fixadas pelo projeto, execute

```bash
lake build --wfail CarrySelfAdjointOperator.NativeRidgeReturnBudgetAudit
lake env lean -DwarningAsError=true CarrySelfAdjointOperator/NativeRidgeReturnBudgetAudit.lean
```

A [auditoria](../CarrySelfAdjointOperator/NativeRidgeReturnBudgetAudit.lean) imprime os axiomas de quatro declarações. A checagem dirigida na HEX com Lean 4.32.0 e dependências locais pré-compiladas registrou apenas `propext`, `Classical.choice` e `Quot.sound`. O verificador `scripts/check_lean_axiom_output.py` aceitou os quatro relatórios. A compilação ampla de dependências foi interrompida por pressão de memória. A integração limpa fica a cargo da auditoria do PR.
