# Asset Forge — AI 3D studio

Browser-based AI 3D asset studio

## Run

Static web app, no build step. Serve the folder and open `index.html`:

```bash
npx serve .
```

> Some AI features call the Claude artifact runtime (`window.claude`) and only work when the app runs as a Claude artifact; the rest of the app works standalone.
