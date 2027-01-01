# C2 com cruzamentos assinados na direção regularizada

## Resultado e alcance

O critério do [PR #130](NativeRidgeReturnBudget.md) admite uma leitura na síntese original de C2. A direção suficiente permite escolher o corte M separadamente para cada vetor e índice radial. A recíproca usa o corte já construído para a cauda exata. Para as duas primeiras dimensões de cada setor, a cota inferior é eventualmente estritamente positiva nesse corte. A prova dessas dimensões usa os certificados theta já presentes no CSA.

Falta controlar o sinal em dimensão arbitrária. Os módulos dependem dos resultados incorporados em #116, #117, #120, #124 e do #130. A normalização E/8 coincide com a do #118. Não há import do ramo aberto desse PR.

## Leitura e erro

No mesmo espaço de Cauchy do CSA, mantenha os pesos e denominadores da fonte completada. Para um vetor de entrada fixo, escreva U=U_M+δU para o valor e C=C_M+δC para o companheiro. Use Q_M para a soma da contribuição central com as duas pernas, isto é, Im⟨U_M,C_M⟩ na convenção de Lean. O pareamento completo é P=Im⟨U,C⟩. A nova cota é

    L_M = Q_M + Im⟨U_M,δC⟩ + Im⟨δU,C_M⟩ − ‖δU‖ ‖δC‖.

O resíduo é exatamente Im⟨δU,δC⟩ + ‖δU‖ ‖δC‖. Logo

    Q_M − nativeSourceC2TailError/2 ≤ L_M ≤ P,
    0 ≤ P − L_M ≤ 2 ‖δU‖ ‖δC‖.

A primeira desigualdade compara as duas cotas no mesmo corte. Pode haver igualdade. Se ambas as caudas têm norma O(ε), o erro remanescente é O(ε²). Os cruzamentos exigem os vetores de cauda ou uma estimativa assinada deles. Não se obtém um algoritmo puramente finito apenas com as cabeças.

[Base analítica](../CarrySelfAdjointOperator/C2CrossedLower.lean). Nos nós regulares a identidade de #116 dá −2P=gap Gamma. Pelo controle radial original, −4 vezes o gap converge a E. Para cada entrada fixa P tende a E/8. O orçamento de #117 faz a diferença P−L tender a zero no corte escolhido. Não há troca entre limites de regularização e de profundidade.

## Teste por direção

Fixe a paridade, a ordem anterior n, r>0, a direção real v do #130 e sua entrada física x. Escreva H para o prefixo canônico de tamanho n+1. Como E(x)=4 vᵀHv, basta que em k arbitrariamente grandes exista algum corte M com

    L_M(k,x) ≥ −r(v · v)/2.

De fato, P domina a cota em todo corte. A convergência de P para vᵀHv/2 força vᵀHv+r(v · v)≥0. A indução regularizada e a não recorrência harmônica dão a conclusão estrita quando os testes valem para todas as direções prescritas. Reciprocamente, positividade definida do prefixo torna E(x)>0 porque a última coordenada de v é 1. O corte de #117 então fornece L_M>0 eventualmente.

- [Equivalência](../CarrySelfAdjointOperator/C2RidgeTest.lean) em `c2RidgeTests_iff_physical`.
- [Casos iniciais](../CarrySelfAdjointOperator/C2RidgeLowOrders.lean) em `c2CrossedLower_first_two`. Para n=0 usa o prefixo 1×1. Para n=1 usa a primeira diagonal positiva e o determinante 2×2 positivo, completando o quadrado. Não pressupõe sinais de ordens superiores.
- `c2RidgeTests_from_three_iff_physical` deixa só n≥2, ou seja, dimensões n+1≥3. As verificações numéricas em dimensões maiores não são premissas.

## Validação

Na raiz do CSA com os pins do projeto:

```bash
lake build --wfail CarrySelfAdjointOperator.C2RidgeAudit
lake env lean -DwarningAsError=true CarrySelfAdjointOperator/C2RidgeAudit.lean
```

A validação dirigida na HEX usou Lean 4.32.0 com dependências locais pré-compiladas e avisos como erros. O verificador do repositório aceitou os dez relatórios de axiomas (propext, Classical.choice, Quot.sound). A auditoria do PR verifica a integração em checkout separado.
